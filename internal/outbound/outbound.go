// Package outbound makes the gateway's outbound HTTP clients: provider calls, cloud token
// sources, the route classifier, webhooks and billing exporters. None follows a redirect: the 3xx
// answer itself is the response, so a provider's or a receiver's redirect is never followed with
// the request's credentials and body. The callers treat a 3xx as a failed attempt.
package outbound

import (
	"net/http"
	"time"
)

// Client is an HTTP client with the timeout (0: none) that never follows a redirect.
func Client(timeout time.Duration) *http.Client {
	return &http.Client{Timeout: timeout, CheckRedirect: NoRedirect}
}

// NoRedirect is the redirect policy of every outbound client: the 3xx answer is the response.
func NoRedirect(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }

// IsRedirect tells a 3xx status.
func IsRedirect(status int) bool { return status >= 300 && status < 400 }
