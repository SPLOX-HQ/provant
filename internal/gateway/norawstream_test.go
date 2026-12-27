package gateway

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestNoRawStream reads the gateway's own source: the stream paths keep no copy of the stream, and
// every charge passes the client's request with either the provider's whole answer or a stream
// session's report, never a stream.
//
//   - streamAttempt (proxy.go) reads no body whole (no io.ReadAll; readCapped only for an error
//     status's body, capped) and keeps no bytes.Buffer or strings.Builder; a []byte it makes has a
//     constant size. The session it opens (openEdge) is given the line cap (maxStreamLine);
//   - every s.charge call in the package's runtime code passes map[string]any{"response": ...} or
//     map[string]any{"report": ...}, one member, and charge itself builds its input with
//     "request": c.req;
//   - no composite literal of the runtime code has a "stream" member whose value is not a bool
//     (a request's "stream": true is one; a charge input {"stream": [raw]} is not).
//   - only sendAttempt and streamAttempt open a provider, and what they read of it (rb, buf) goes to
//     the core and nowhere else: never to the client.
func TestNoRawStream(t *testing.T) {
	fset := token.NewFileSet()
	files := map[string]*ast.File{}
	names, _ := filepath.Glob("*.go")
	for _, n := range names {
		if strings.HasSuffix(n, "_test.go") {
			continue
		}
		f, err := parser.ParseFile(fset, n, nil, parser.ParseComments)
		if err != nil {
			t.Fatal(err)
		}
		files[n] = f
	}
	src := func(n ast.Node) string {
		b, _ := os.ReadFile(fset.File(n.Pos()).Name())
		return string(b[fset.Position(n.Pos()).Offset:fset.Position(n.End()).Offset])
	}
	funcOf := func(file, name string) *ast.FuncDecl {
		for _, d := range files[file].Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Name.Name == name {
				return fd
			}
		}
		t.Fatalf("%s: no func %s", file, name)
		return nil
	}
	var bad []string

	// 1. The stream paths.
	fd := funcOf("proxy.go", "streamAttempt")
	body := src(fd.Body)
	for _, whole := range []string{"io.ReadAll", "bytes.Buffer", "strings.Builder"} {
		if strings.Contains(body, whole) {
			bad = append(bad, "streamAttempt: keeps the stream ("+whole+")")
		}
	}
	if n := strings.Count(body, "readCapped("); n > 1 {
		bad = append(bad, "streamAttempt: readCapped more than once (only an error status's body may be read whole)")
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if x, ok := n.(*ast.CallExpr); ok {
			if id, ok := x.Fun.(*ast.Ident); ok && id.Name == "make" && len(x.Args) > 1 && strings.Contains(src(x.Args[0]), "byte") {
				_, sum := x.Args[1].(*ast.BinaryExpr)
				_, lit := x.Args[1].(*ast.BasicLit)
				if !sum && !lit {
					bad = append(bad, "streamAttempt: a []byte of a size that is not constant: "+src(x))
				}
			}
		}
		return true
	})
	if !strings.Contains(src(funcOf("edge.go", "openEdge").Body), `"line_cap": maxStreamLine()`) {
		bad = append(bad, "openEdge: the session is not given the line cap")
	}

	// 2. Every charge.
	calls := 0
	for n, f := range files {
		ast.Inspect(f, func(node ast.Node) bool {
			call, ok := node.(*ast.CallExpr)
			if !ok {
				return true
			}
			sel, ok := call.Fun.(*ast.SelectorExpr)
			if !ok || sel.Sel.Name != "charge" || src(sel.X) != "s" {
				return true
			}
			calls++
			if len(call.Args) < 4 {
				bad = append(bad, n+": s.charge with too few arguments: "+src(call))
				return true
			}
			lit, ok := call.Args[3].(*ast.CompositeLit)
			if !ok || len(lit.Elts) != 1 {
				bad = append(bad, n+": s.charge's answer is not a one-member literal: "+src(call))
				return true
			}
			kv, _ := lit.Elts[0].(*ast.KeyValueExpr)
			k := ""
			if kv != nil {
				if bl, ok := kv.Key.(*ast.BasicLit); ok {
					k, _ = strconv.Unquote(bl.Value)
				}
			}
			if k != "response" && k != "report" {
				bad = append(bad, n+": s.charge with an answer member that is not response or report: "+src(call))
			}
			return true
		})
	}
	if calls < 2 {
		bad = append(bad, "fewer than 2 s.charge calls found: the check does not see the code")
	}
	if cb := src(funcOf("proxy.go", "charge").Body); !strings.Contains(cb, `"request": c.req`) {
		bad = append(bad, `proxy.go charge: the input does not pass "request": c.req`)
	}

	// 3. No {"stream": <not a bool>}.
	for n, f := range files {
		ast.Inspect(f, func(node ast.Node) bool {
			kv, ok := node.(*ast.KeyValueExpr)
			if !ok {
				return true
			}
			bl, ok := kv.Key.(*ast.BasicLit)
			if !ok || bl.Kind != token.STRING {
				return true
			}
			if k, _ := strconv.Unquote(bl.Value); k != "stream" {
				return true
			}
			switch v := src(kv.Value); {
			case v == "true" || v == "false":
			case strings.Contains(v, "== true") || strings.Contains(v, "!= true"):
			default:
				bad = append(bad, n+": a \"stream\" member that is not a bool: "+src(kv))
			}
			return true
		})
	}

	// 4. A provider's bytes go to the core alone. None of these functions is given the client's writer
	// (feed writes the pieces the core answers).
	toCore := map[string]bool{"s.answer": true, "s.fault": true, "s.charge": true, "feed": true, "resp.Body.Read": true}
	opens, uses := 0, 0
	for n, f := range files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			attempt := n == "proxy.go" && (fd.Name.Name == "sendAttempt" || fd.Name.Name == "streamAttempt")
			var path []ast.Node
			ast.Inspect(fd, func(node ast.Node) bool {
				if node == nil {
					path = path[:len(path)-1]
					return true
				}
				path = append(path, node)
				if call, ok := node.(*ast.CallExpr); ok && src(call.Fun) == "s.openProvider" {
					opens++
					if !attempt {
						bad = append(bad, n+" "+fd.Name.Name+": opens a provider")
					}
				}
				id, ok := node.(*ast.Ident)
				if !attempt || !ok || id.Name != "rb" && id.Name != "buf" {
					return true
				}
				for i := len(path) - 1; i >= 0; i-- {
					switch x := path[i].(type) {
					case *ast.CallExpr:
						if toCore[src(x.Fun)] {
							uses++
							return true
						}
					case *ast.AssignStmt:
						if x.Lhs[0] == id {
							return true
						}
					case *ast.ValueSpec:
						return true
					}
				}
				bad = append(bad, fd.Name.Name+": a provider's bytes outside the core: "+src(path[len(path)-2]))
				return true
			})
		}
	}
	if opens != 2 || uses < 5 {
		bad = append(bad, "the check of a provider's bytes does not see the code")
	}
	if len(bad) > 0 {
		t.Fatal("raw stream:\n  " + strings.Join(bad, "\n  "))
	}
	t.Logf("PASS no raw stream: streamAttempt keeps no buffer that grows with a stream, %d s.charge calls each pass response or report with the client's request, no {\"stream\": ...} charge input", calls)
}
