package tests

import (
	"math"
	"slices"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// Exercise the exact gateway wire, including the int64 boundary on the Go side.
func TestPriceBooks(t *testing.T) {
	for _, backend := range []string{"exec", "lib"} {
		t.Run(backend, func(t *testing.T) {
			c, err := core.Open(backend, "../app")
			if err != nil {
				t.Fatal(err)
			}
			book := func(mode string, r int64) any {
				return map[string]any{"round": mode, "rates": []int64{r, 1, 1, 1, 1}}
			}
			request := map[string]any{
				"usage": []int64{math.MaxInt64, 0, 0, 0, 0},
				"books": []any{book("total", 1000000)},
			}
			var out struct {
				Amounts []int64 `json:"amounts"`
			}
			check := func(want ...int64) {
				t.Helper()
				if err := c.RunJSON("price_books", request, &out); err != nil || !slices.Equal(out.Amounts, want) {
					t.Fatalf("got %v, %v; want %v", out.Amounts, err, want)
				}
			}
			check(math.MaxInt64)
			request["books"] = []any{book("total", 1000001)}
			if err := c.RunJSON("price_books", request, &out); err == nil {
				t.Fatal("accepted an amount outside int64")
			}
			request["usage"] = []int64{1, 2, 3, 4, 5}
			request["books"] = []any{book("bucket", 1), book("total", 1), book("total", 1000000), book("output_bucket", 1)}
			check(5, 1, 2, 4)
			request["books"] = []any{book("bucket", 1), book("unknown", 1)}
			if err := c.RunJSON("price_books", request, &out); err == nil {
				t.Fatal("accepted an invalid rounding mode")
			}
		})
	}
}
