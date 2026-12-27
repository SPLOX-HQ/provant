package gateway

import "testing"

func TestChatReplayBoundary(t *testing.T) {
	ns := historyFixture(t)
	ns.file.History.ChatReplay = "on"
	if ns.loadHistory() == nil {
		t.Fatal("accepted unknown reasoning visibility policy")
	}
	if !replayJSON([]byte(`{"content":"a\ud83c\udf11\ufffd\\uD800"}`)) {
		t.Fatal("rejected valid escapes")
	}
	for _, raw := range []string{
		`{"messages":[{"id":"a","\u0069d":"b"}]}`, `{"store":false,"store":true}`,
		`{"content":"\ud800"}`, `{"content":"\udfff\ud800"}`, "{\"content\":\"\xff\"}", `{} {}`,
	} {
		if replayJSON([]byte(raw)) {
			t.Errorf("accepted ambiguous input %q", raw)
		}
	}
}
