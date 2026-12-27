// Package besttime judges the timing criteria of the tests on their best run. The machine the
// tests run on is shared: load only adds time (and only takes rate away), so a bound on a time
// holds when the fastest of a few runs meets it, and a bound on a rate when the highest does.
// Correctness is each run's own: a run that answers wrong fails the test whatever its time. Every
// run is printed (a line starting with RUN), then the judgement.
package besttime

import (
	"testing"
	"time"
)

// Runs is how many runs a criterion gets at most (it stops at the first run that meets it).
const Runs = 3

// Within runs f, which returns one run's time (and fails t itself when the run answers wrong), up
// to Runs times, until a run takes at most bound; it fails t when the fastest run took longer.
// It returns the fastest time.
func Within(t testing.TB, what string, bound time.Duration, f func(run int) time.Duration) time.Duration {
	t.Helper()
	best := time.Duration(-1)
	for i := 1; i <= Runs; i++ {
		d := f(i)
		t.Logf("RUN %s: run %d of at most %d: %v (bound %v)", what, i, Runs, d.Round(time.Millisecond), bound)
		if best < 0 || d < best {
			best = d
		}
		if best <= bound {
			break
		}
	}
	if best > bound {
		t.Fatalf("%s: the fastest of %d runs took %v, more than %v", what, Runs, best.Round(time.Millisecond), bound)
	}
	t.Logf("%s: fastest run %v, within %v", what, best.Round(time.Millisecond), bound)
	return best
}

// AtLeast runs f, which returns one run's rate (or ratio), up to Runs times, until a run reaches
// want; it fails t when the highest run stayed below. It returns the highest value.
func AtLeast(t testing.TB, what string, want float64, f func(run int) float64) float64 {
	t.Helper()
	best := -1.0
	for i := 1; i <= Runs; i++ {
		v := f(i)
		t.Logf("RUN %s: run %d of at most %d: %.3f (want at least %.3f)", what, i, Runs, v, want)
		best = max(best, v)
		if best >= want {
			break
		}
	}
	if best < want {
		t.Fatalf("%s: the highest of %d runs is %.3f, below %.3f", what, Runs, best, want)
	}
	t.Logf("%s: highest run %.3f, at least %.3f", what, best, want)
	return best
}
