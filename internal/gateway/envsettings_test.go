package gateway

import (
	"os"
	"testing"
	"time"
)

// Each integer setting through envint: its default when unset, empty, not a number or out of its
// range, and its own rule for 0 (an error for the positive ones, "off" for the health cache) and
// its own upper bound.
func TestEnvSettings(t *testing.T) {
	type check struct {
		value string // "" with unset: the variable is not set
		unset bool
		want  any
	}
	file250 := 250
	fileNeg := -5
	settings := []struct {
		name   string
		get    func() any
		checks []check
	}{
		{"PROVANT_LEDGER_BATCH_WAIT_MS", func() any { return ledgerBatchWait() }, []check{
			{"", true, time.Duration(0)}, {"abc", false, time.Duration(0)}, {"0", false, time.Duration(0)},
			{"-2", false, time.Duration(0)}, {"3", false, 3 * time.Millisecond}, {"50", false, 5 * time.Millisecond}}},
		{"PROVANT_LEDGER_WRITERS", func() any { return ledgerWriters() }, []check{
			{"", true, 16}, {"x", false, 16}, {"0", false, 16}, {"-1", false, 16}, {"4", false, 4}}},
		{"PROVANT_REPORT_CHUNK", func() any { return reportChunk() }, []check{
			{"", true, reportChunkDefault}, {"many", false, reportChunkDefault}, {"0", false, reportChunkDefault},
			{"-100", false, reportChunkDefault}, {"7", false, 7}, {"999999999", false, reportChunkMax}}},
		{"PROVANT_REPORT_TIMEOUT", func() any { return reportTimeout() }, []check{
			{"", true, 60 * time.Second}, {"1m", false, 60 * time.Second}, {"0", false, 60 * time.Second},
			{"-1", false, 60 * time.Second}, {"5", false, 5 * time.Second}}},
		{"PROVANT_HEALTH_CACHE_MS", func() any { return healthCacheTTL(nil) }, []check{
			{"", true, time.Second}, {"soon", false, time.Second}, {"0", false, time.Duration(0)},
			{"-1", false, time.Second}, {"40", false, 40 * time.Millisecond}}},
		{"PROVANT_HEALTH_CACHE_MS", func() any { return healthCacheTTL(&file250) }, []check{
			{"", true, 250 * time.Millisecond}, {"x", false, 250 * time.Millisecond}, {"0", false, time.Duration(0)},
			{"-1", false, 250 * time.Millisecond}, {"40", false, 40 * time.Millisecond}}},
		{"PROVANT_HEALTH_CACHE_MS", func() any { return healthCacheTTL(&fileNeg) }, []check{
			{"", true, time.Second}}},
	}
	for _, s := range settings {
		for _, c := range s.checks {
			if c.unset {
				t.Setenv(s.name, "x") // registers the restore; then removed below
				unsetenv(t, s.name)
			} else {
				t.Setenv(s.name, c.value)
			}
			if got := s.get(); got != c.want {
				t.Errorf("%s=%q (unset %v): got %v, want %v", s.name, c.value, c.unset, got, c.want)
			}
		}
	}
}

func unsetenv(t *testing.T, name string) {
	t.Helper()
	if err := os.Unsetenv(name); err != nil {
		t.Fatal(err)
	}
}
