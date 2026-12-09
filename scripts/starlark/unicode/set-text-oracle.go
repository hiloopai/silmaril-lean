// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func require(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func read(path string) []byte {
	b, err := os.ReadFile(path)
	require(err == nil, "%s: %v", path, err)
	return b
}

func run(path string, opts *syntax.FileOptions) (starlark.StringDict, error) {
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-text"}, path, read(path), nil)
}

func value(globals starlark.StringDict, name string) []byte {
	text, ok := starlark.AsString(globals[name])
	require(ok, "%s is not a string", name)
	return []byte(text)
}

func effects(globals starlark.StringDict, want string) {
	got := globals["events"]
	require(got != nil && got.String() == want, "effects: got %v, want %s", got, want)
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2,
		"expected Go 1.25.14 and a fixture directory")
	dir := os.Args[1]
	zero, enabled := &syntax.FileOptions{}, &syntax.FileOptions{Set: true}
	path := filepath.Join(dir, "success.star")
	_, err := run(path, zero)
	require(err != nil && strings.Contains(err.Error(), "does not support sets"), "zero opts: %v", err)
	for _, opts := range []*syntax.FileOptions{zero, enabled} {
		globals, err := run(filepath.Join(dir, "shadow.star"), opts)
		require(err == nil && bytes.Equal(value(globals, "out"), []byte(`["雪"]`)), "lexical set, opts Set=%t: %v", opts.Set, err)
	}
	fmt.Println("zero-options rejection and both lexical-shadowing controls passed")
	globals, err := run(path, enabled)
	require(err == nil, "%v", err)
	effects(globals, "[1, 2, 3, 4]")
	for _, name := range strings.Fields(string(read(filepath.Join(dir, "globals.txt")))) {
		got := value(globals, name)
		require(bytes.Equal(got, read(filepath.Join(dir, name+".bytes"))), "%s differs from checked bytes", name)
		fmt.Printf("%s: %d output bytes match\n", name, len(got))
	}
	faults, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(faults) == 11, "fault fixtures: %v", err)
	for _, path := range faults {
		stem := strings.TrimSuffix(path, ".star")
		name := filepath.Base(stem)
		globals, err := run(path, enabled)
		diag, diagErr := os.ReadFile(stem + ".diag")
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", name, err, diag)
			require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", name)
			effects(globals, "[1, 2]")
			fmt.Printf("%s: Go error %q, reached [1, 2]\n", name, diag)
		} else {
			require(os.IsNotExist(diagErr) && err == nil, "%s: %v / %v", name, diagErr, err)
			got := value(globals, "out")
			require(bytes.Equal(got, read(stem+".bytes")), "%s: differing Go bytes", name)
			effects(globals, "[1, 2, 9]")
			fmt.Printf("%s: checked-only fault; Go returns %d bytes (sha256 %x), reached [1, 2, 9]\n", name, len(got), sha256.Sum256(got))
		}
	}
}
