package process

import (
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestCommandLine: the version and the help are printed, arguments the program does not know are
// refused, and none of it, nor a config file that does not exist, leaves a database behind.
func TestCommandLine(t *testing.T) {
	bin, dir := testproc.Build(t), t.TempDir()
	for _, c := range []struct {
		args string
		code int
		out  string
	}{
		{"version", 0, "provant " + gateway.Version + "\n"},
		{"--version", 0, "provant " + gateway.Version + "\n"},
		{"help", 0, "Usage:"},
		{"--help", 0, "Usage:"},
		{"--port 1", 2, "unknown arguments: --port 1"},
		{"a.json b.json", 2, "unknown arguments: a.json b.json"},
		{"frobnicate", 1, "config refused"},
		{"mcp missing.json", 1, "config refused"},
	} {
		cmd := exec.Command(bin, strings.Fields(c.args)...)
		cmd.Dir, cmd.Env = dir, []string{"PATH=" + os.Getenv("PATH")}
		out, _ := cmd.CombinedOutput()
		if code := cmd.ProcessState.ExitCode(); code != c.code || !strings.Contains(string(out), c.out) {
			t.Fatalf("provant %s: exit %d, want %d with %q:\n%s", c.args, code, c.code, c.out, out)
		}
	}
	if left, err := os.ReadDir(dir); err != nil || len(left) != 0 {
		t.Fatalf("files left behind: %v, %v", left, err)
	}
}
