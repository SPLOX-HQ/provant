package outbound

import (
	"go/ast"
	"go/parser"
	"go/token"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
)

// TestClientDoesNotFollow: a 302 to a second server is answered as it came; the second server
// gets no request, so no Authorization header and no body reach it.
func TestClientDoesNotFollow(t *testing.T) {
	var hits atomic.Int32
	other := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { hits.Add(1) }))
	defer other.Close()
	for _, code := range []int{301, 302, 303, 307, 308} {
		first := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			http.Redirect(w, r, other.URL+"/steal", code)
		}))
		req, _ := http.NewRequest("POST", first.URL, strings.NewReader(`{"prompt":"secret"}`))
		req.Header.Set("Authorization", "Bearer sk-secret")
		resp, err := Client(0).Do(req)
		first.Close()
		if err != nil || resp.StatusCode != code {
			t.Fatalf("%d: %v %v", code, resp, err)
		}
		resp.Body.Close()
	}
	if hits.Load() != 0 {
		t.Fatalf("the redirect target got %d requests", hits.Load())
	}
}

// runtimeDirs are the directories of this module's packages linked into cmd/provant: the
// runtime code (test helpers such as internal/testproc are not in it).
func runtimeDirs(t *testing.T) []string {
	out, err := exec.Command("go", "list", "-deps", "-f", "{{if not .Standard}}{{.ImportPath}} {{.Dir}}{{end}}", "github.com/SPLOX-HQ/provant/cmd/provant").Output()
	if err != nil {
		t.Fatalf("go list: %v", err)
	}
	var dirs []string
	for _, l := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		if ip, dir, ok := strings.Cut(l, " "); ok && (ip == "github.com/SPLOX-HQ/provant" || strings.HasPrefix(ip, "github.com/SPLOX-HQ/provant/")) {
			dirs = append(dirs, dir)
		}
	}
	if len(dirs) < 3 {
		t.Fatalf("go list found %d packages of the module in cmd/provant: %q", len(dirs), out)
	}
	return dirs
}

// TestNoFollowingClientsInRuntime: runtime code (the module's packages linked into cmd/provant,
// without tests) makes every http.Client with a CheckRedirect policy (outbound.Client), and never
// uses http.Get, http.Post, http.Head, http.PostForm or http.DefaultClient, which follow
// redirects.
func TestNoFollowingClientsInRuntime(t *testing.T) {
	var bad []string
	for _, dir := range runtimeDirs(t) {
		files, _ := filepath.Glob(filepath.Join(dir, "*.go"))
		for _, path := range files {
			if strings.HasSuffix(path, "_test.go") {
				continue
			}
			fset := token.NewFileSet()
			f, err := parser.ParseFile(fset, path, nil, 0)
			if err != nil {
				t.Fatal(err)
			}
			ast.Inspect(f, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.CompositeLit:
					if sel, ok := x.Type.(*ast.SelectorExpr); ok && sel.Sel.Name == "Client" && isIdent(sel.X, "http") {
						has := false
						for _, e := range x.Elts {
							if kv, ok := e.(*ast.KeyValueExpr); ok && isIdent(kv.Key, "CheckRedirect") {
								has = true
							}
						}
						if !has {
							bad = append(bad, fset.Position(x.Pos()).String()+": http.Client without CheckRedirect (use outbound.Client)")
						}
					}
				case *ast.SelectorExpr:
					if isIdent(x.X, "http") {
						switch x.Sel.Name {
						case "Get", "Post", "Head", "PostForm", "DefaultClient":
							bad = append(bad, fset.Position(x.Pos()).String()+": http."+x.Sel.Name+" follows redirects")
						}
					}
				}
				return true
			})
		}
	}
	if len(bad) > 0 {
		t.Fatalf("outbound clients that follow redirects:\n%s", strings.Join(bad, "\n"))
	}
}

func isIdent(e ast.Expr, name string) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == name
}
