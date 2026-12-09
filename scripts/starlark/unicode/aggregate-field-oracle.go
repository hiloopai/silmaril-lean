// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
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

func read(dir, name string) string {
	data, err := os.ReadFile(filepath.Join(dir, name))
	require(err == nil, "%s: %v", name, err)
	return string(data)
}

func execute(dir, name string) (starlark.StringDict, error) {
	return starlark.ExecFile(&starlark.Thread{Name: name}, name+".star", read(dir, name+".star"), nil)
}

func value(gs starlark.StringDict, name string) string {
	text, ok := starlark.AsString(gs[name])
	require(ok, "%s is not a string", name)
	return text
}

func effects(gs starlark.StringDict, want string) {
	v := gs["events"]
	require(v != nil && v.String() == want, "effects: got %v, want %s", v, want)
}

// This Go-only control uses text/tuple keys and set mutation outside the checked profile.
func auditSets() {
	const source = `
empty = repr(set())
s = set(['z', 1.0, ('雪',), 'z', 1])
initial = repr(s)
s.remove(1)
s.add(1)
changed = str(s)
`
	gs, err := starlark.ExecFileOptions(&syntax.FileOptions{Set: true},
		&starlark.Thread{Name: "sets"}, "sets.star", source, nil)
	require(err == nil, "Go-only set audit: %v", err)
	for _, pair := range [][2]string{
		{"empty", `set([])`},
		{"initial", `set(["z", 1.0, ("雪",)])`},
		{"changed", `set(["z", ("雪",), 1])`},
	} {
		text := value(gs, pair[0])
		require(text == pair[1], "Go-only set %s: %q != %q", pair[0], text, pair[1])
		fmt.Printf("Go-only set %s: %s\n", pair[0], text)
	}
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2, "expected Go 1.25.14 and a fixture directory")
	auditSets()
	dir := os.Args[1]
	gs, err := execute(dir, "success")
	require(err == nil, "%v", err)
	effects(gs, "[1, 2, 3, 4]")
	for _, name := range strings.Fields(read(dir, "globals.txt")) {
		text := value(gs, name)
		require(text == read(dir, name+".bytes"), "%s differs from checked bytes", name)
		fmt.Printf("%s: %d bytes match\n", name, len(text))
	}

	for _, row := range strings.Split(strings.TrimSpace(read(dir, "faults.txt")), "\n") {
		name, message, fault := strings.Cut(row, "\t")
		gs, err := execute(dir, name)
		effects(gs, "[1, 2]")
		if fault {
			require(err != nil && err.Error() == message && gs["out"] == nil,
				"%s: want fault %q, got %v", name, message, err)
			fmt.Printf("%s: Go faults %q; reached [1, 2]\n", name, message)
		} else {
			require(err == nil, "%s failed in Go: %v", name, err)
			text := value(gs, "out")
			require(text == read(dir, name+".go-expected"), "%s unexpected Go bytes", name)
			fmt.Printf("%s: Go succeeds with %d bytes (sha256 %x); reached [1, 2]\n",
				name, len(text), sha256.Sum256([]byte(text)))
		}
	}
}
