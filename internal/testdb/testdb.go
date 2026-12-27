// Package testdb gives each test a fresh database: SQLite in a temp dir by default, or a new
// Postgres database when PROVANT_TEST_DB is a postgres:// URL (dropped when the test ends).
package testdb

import (
	"crypto/rand"
	"database/sql"
	"encoding/hex"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"testing"

	_ "github.com/jackc/pgx/v5/stdlib"
)

// Backend names the backend the tests run on.
func Backend() string {
	if strings.HasPrefix(os.Getenv("PROVANT_TEST_DB"), "postgres") {
		return "postgres"
	}
	return "sqlite"
}

// URL is a fresh, empty database for one test.
func URL(t testing.TB) string {
	base := os.Getenv("PROVANT_TEST_DB")
	if !strings.HasPrefix(base, "postgres") {
		return "sqlite:" + filepath.Join(t.TempDir(), "provant.db")
	}
	var b [6]byte
	rand.Read(b[:])
	name := "provant_test_" + hex.EncodeToString(b[:])
	admin, err := sql.Open("pgx", base)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := admin.Exec("CREATE DATABASE " + name); err != nil {
		t.Fatalf("create database: %v", err)
	}
	t.Cleanup(func() {
		admin.Exec("DROP DATABASE IF EXISTS " + name + " WITH (FORCE)")
		admin.Close()
	})
	u, err := url.Parse(base)
	if err != nil {
		t.Fatal(err)
	}
	u.Path = "/" + name
	return u.String()
}
