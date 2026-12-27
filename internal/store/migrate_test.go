package store_test

import (
	"fmt"
	"os"
	"os/exec"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// The helper process of TestMigrateConcurrent: opens PROVANT_MIGRATE_DB (which migrates it) and
// prints the migrations it applied itself.
func TestMain(m *testing.M) {
	if url := os.Getenv("PROVANT_MIGRATE_DB"); url != "" {
		var applied []string
		var mu sync.Mutex
		store.MigrateLog = func(m store.Migration, _ time.Duration) {
			mu.Lock()
			applied = append(applied, m.Name)
			mu.Unlock()
		}
		st, err := store.Open(url)
		if err != nil {
			fmt.Println("ERROR", err)
			os.Exit(1)
		}
		st.Close()
		fmt.Println("APPLIED", strings.Join(applied, ","))
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// Migrations are numbered, ordered and unique per dialect, and both dialects have the same list.
func TestMigrationFiles(t *testing.T) {
	pg, err := store.Migrations("postgres")
	if err != nil {
		t.Fatal(err)
	}
	sq, err := store.Migrations("sqlite")
	if err != nil {
		t.Fatal(err)
	}
	if len(pg) != len(sq) {
		t.Fatalf("postgres %d migrations, sqlite %d", len(pg), len(sq))
	}
	for i := range pg {
		if pg[i].Version != i+1 || pg[i].Name != sq[i].Name {
			t.Fatalf("migration %d: %s / %s", i+1, pg[i].Name, sq[i].Name)
		}
	}
	t.Logf("PASS %d migrations, numbered 1..%d, the same names on both dialects", len(pg), len(pg))
}

// Three processes start at once on one fresh database: all come up, each migration is applied
// exactly once (by one of them), schema_version lists each once, in order; a fourth start
// applies nothing.
func TestMigrateConcurrent(t *testing.T) {
	url := testdb.URL(t)
	ms, _ := store.Migrations(testdb.Backend())
	run := func() (string, error) {
		cmd := exec.Command(os.Args[0], "-test.run=^$")
		cmd.Env = append(os.Environ(), "PROVANT_MIGRATE_DB="+url)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
	var wg sync.WaitGroup
	outs := make([]string, 3)
	errs := make([]error, 3)
	for i := 0; i < 3; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			outs[i], errs[i] = run()
		}(i)
	}
	wg.Wait()
	count := map[string]int{}
	for i := range outs {
		if errs[i] != nil {
			t.Fatalf("process %d: %v %s", i, errs[i], outs[i])
		}
		line := strings.TrimSpace(outs[i][strings.LastIndex(outs[i], "APPLIED")+len("APPLIED"):])
		for _, n := range strings.Split(line, ",") {
			if n != "" {
				count[n]++
			}
		}
	}
	for _, m := range ms {
		if count[m.Name] != 1 {
			t.Fatalf("migration %s applied %d times (%v)", m.Name, count[m.Name], outs)
		}
	}
	st, err := store.Open(url)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	vs, err := st.SchemaVersion(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	if len(vs) != len(ms) {
		t.Fatalf("schema_version: %d rows, %d migrations", len(vs), len(ms))
	}
	for i, v := range vs {
		if v.Version != ms[i].Version || v.Sum != ms[i].Sum {
			t.Fatalf("schema_version row %d: %+v", i, v)
		}
	}
	// The schema is there.
	for _, q := range []string{
		`SELECT token_id FROM audit WHERE 1 = 0`, `SELECT payload FROM conversation_turns WHERE 1 = 0`,
		`SELECT pricing FROM ledger WHERE 1 = 0`, `SELECT payload, next_due FROM settlements WHERE 1 = 0`,
	} {
		if _, err := st.DB.Exec(q); err != nil {
			t.Fatalf("schema: %v", err)
		}
	}
	out, err := run()
	if err != nil || strings.TrimSpace(out[strings.LastIndex(out, "APPLIED")+7:]) != "" {
		t.Fatalf("a fourth start applied: %q %v", out, err)
	}
	t.Logf("PASS 3 processes at once on %s: each of %d migrations applied once (%v), schema_version in order; a 4th start applies none",
		testdb.Backend(), len(ms), count)
}

// A migration whose file changed after it was applied is refused at start.
func TestMigrateChangedFile(t *testing.T) {
	url := testdb.URL(t)
	st, err := store.Open(url)
	if err != nil {
		t.Fatal(err)
	}
	st.DB.Exec(`UPDATE schema_version SET sha256 = 'x' WHERE version = 1`)
	st.Close()
	if _, err := store.Open(url); err == nil || !strings.Contains(err.Error(), "another content") {
		t.Fatalf("changed migration: %v", err)
	}
}
