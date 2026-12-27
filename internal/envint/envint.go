// Package envint reads the gateway's integer settings from the environment, one way for all of
// them.
package envint

import (
	"os"
	"strconv"
)

// Get is the environment variable name read as a decimal integer, when it is set, reads as one and
// is at least least; otherwise def (unset, empty, not a number, or below least). A variable whose
// 0 means "off" passes least 0; one that must be positive passes 1. Any upper bound is the
// caller's.
func Get(name string, def, least int) int {
	v, ok := os.LookupEnv(name)
	if !ok {
		return def
	}
	if n, err := strconv.Atoi(v); err == nil && n >= least {
		return n
	}
	return def
}
