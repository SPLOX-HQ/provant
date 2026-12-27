package envint

import "testing"

func TestGet(t *testing.T) {
	const name = "PROVANT_ENVINT_TEST"
	cases := []struct {
		set   bool
		value string
		least int
		want  int
	}{
		// positive (least 1): 0 and below fall back to the default
		{false, "", 1, 7},
		{true, "", 1, 7},
		{true, "abc", 1, 7},
		{true, "12ms", 1, 7},
		{true, "1.5", 1, 7},
		{true, "0", 1, 7},
		{true, "-3", 1, 7},
		{true, "1", 1, 1},
		{true, "250", 1, 250},
		{true, " 5", 1, 7},
		// zero allowed (least 0): 0 is a value, below 0 falls back
		{false, "", 0, 7},
		{true, "", 0, 7},
		{true, "x", 0, 7},
		{true, "0", 0, 0},
		{true, "-1", 0, 7},
		{true, "40", 0, 40},
	}
	for _, c := range cases {
		if c.set {
			t.Setenv(name, c.value)
		} else {
			t.Setenv(name, "")
		}
		if got := Get(name, 7, c.least); got != c.want {
			t.Errorf("%s=%q (set %v), least %d: got %d, want %d", name, c.value, c.set, c.least, got, c.want)
		}
	}
}
