package gateway

import "testing"

// TestCSVText: the ledger CSV's text cells: =, +, -, @, a tab or a carriage return at the start
// gets a ' before it; nothing else changes.
func TestCSVText(t *testing.T) {
	for in, want := range map[string]string{
		"=1+2": "'=1+2", "+1": "'+1", "-1.5": "'-1.5", "@SUM(A1)": "'@SUM(A1)", "\tx": "'\tx", "\rx": "'\rx",
		"": "", "alice": "alice", "a=b": "a=b", "'quoted": "'quoted", "1.5": "1.5", " =x": " =x",
	} {
		if got := csvText(in); got != want {
			t.Errorf("csvText(%q) = %q, want %q", in, got, want)
		}
	}
}
