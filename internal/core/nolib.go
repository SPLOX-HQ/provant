//go:build !cgo

package core

import (
	"errors"
	"sync/atomic"
)

// Inits counts runtime initializations; without cgo the lib core is not built in.
var Inits atomic.Int32

func newLib() (backend, error) {
	return nil, errors.New("PROVANT_CORE=lib: this binary was built without cgo, so the core library is not linked in; rebuild with CGO_ENABLED=1 or set PROVANT_CORE=exec")
}

// SlotStats: without cgo there are no core slots.
func SlotStats() (n, stackMB int, releasedBytes, releases uint64) { return 0, 0, 0, 0 }
