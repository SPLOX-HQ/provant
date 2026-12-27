package gateway_test

import (
	"net/http"
	"testing"
)

type checkLiveTransport struct{ t *testing.T }

func (c checkLiveTransport) RoundTrip(r *http.Request) (*http.Response, error) {
	if _, ok := r.Context().Deadline(); ok {
		c.t.Error("unexpected absolute deadline at upstream transport")
	}
	return http.DefaultTransport.RoundTrip(r)
}

func TestLivenessOnlyNativeResponses(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	e.edit(func(f, _ map[string]any) { f["limits"] = map[string]any{"liveness_only": true} })
	e.srv.Client.Transport = checkLiveTransport{t}
	for _, stream := range []bool{false, true} {
		body := respBody("resp", "hello", map[string]any{"user": "alice", "stream": stream})
		r := e.do("POST", "/v1/responses", body, map[string]string{"Authorization": "Bearer " + appKey})
		if r.Status != 200 {
			t.Fatalf("stream=%t: HTTP %d", stream, r.Status)
		}
	}
}

func TestLivenessOnlySettlement(t *testing.T) {
	for _, policy := range []string{"", "reserved", "postpaid"} {
		e := pricedPolicy(t, policy)
		e.config["limits"] = map[string]any{"liveness_only": true, "stream_max_seconds": 0, "upstream_timeout_seconds": 0}
		err := e.reload(t)
		if policy != "postpaid" {
			if err == nil {
				t.Errorf("accepted liveness_only with policy %q", policy)
			}
			continue
		}
		if err != nil {
			t.Fatal(err)
		}
		e.srv.Client.Transport = checkLiveTransport{t}
		testExternalStreams(t, e) // chat and Responses, with and without streaming
		fail := http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
			e.providerCalls.Add(1)
			w.WriteHeader(500)
		})
		e.override.Store(&fail)
		if r := e.request("uncertain"); r.Status < 500 {
			t.Fatalf("expected ambiguous failure, got %d", r.Status)
		}
		if _, err := e.st.PurgeIdempotency(t.Context(), 1<<60); err != nil {
			t.Fatal(err)
		}
		if r := e.request("uncertain"); r.Status != 409 || e.providerCalls.Load() != 1 {
			t.Errorf("retry after cleanup: HTTP %d, %d dispatches", r.Status, e.providerCalls.Load())
		}
	}
}
