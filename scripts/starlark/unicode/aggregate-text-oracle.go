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

func value(globals starlark.StringDict, name string) string {
	text, ok := starlark.AsString(globals[name])
	require(ok, "%s is not a string", name)
	return text
}

func effects(gs starlark.StringDict, expected string) {
	v := gs["events"]
	require(v != nil && v.String() == expected, "effects: got %v, want %s", v, expected)
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2, "expected Go 1.25.14 and a fixture directory")
	dir := os.Args[1]
	gs, err := execute(dir, "success")
	require(err == nil, "%v", err)
	effects(gs, "[1, 2, 3]")
	for _, name := range strings.Fields(read(dir, "globals.txt")) {
		text := value(gs, name)
		require(text == read(dir, name+".bytes"), "%s differs from checked bytes", name)
		fmt.Printf("%s: %d bytes match\n", name, len(text))
	}

	gs, err = execute(dir, "field_audit")
	require(err == nil, "%v", err)
	field := `(["x"],)`
	require(value(gs, "fields") == field+"|"+field && value(gs, "brace") == field+"|"+field+"|"+field,
		"unexpected Go field spellings")
	fmt.Printf("Field audit: %s; %s\n", value(gs, "fields"), value(gs, "brace"))

	const arity = "str: got 2 arguments, want exactly 1"
	for _, name := range strings.Fields(read(dir, "faults.txt")) {
		gs, err := execute(dir, name)
		effects(gs, "[1, 2]")
		if name == "arity" {
			require(err != nil && err.Error() == arity && gs["out"] == nil, "arity: %v", err)
			fmt.Printf("%s: %s; reached [1, 2]\n", name, arity)
			continue
		}
		require(err == nil, "%s failed in Go: %v", name, err)
		var want string
		switch name {
		case "cycle_tuple":
			want = `[([...],)]`
		case "cycle_cross":
			want = `[[[...]]]`
		case "first_leaf":
			want = `["` + strings.Repeat("a", 65534) + `", range(3), [[...]]]`
		case "byte_limit":
			want = `["` + strings.Repeat("a", 65533) + `"]`
		case "depth_limit":
			want = strings.Repeat("[", 65) + "0" + strings.Repeat("]", 65)
		case "work_limit":
			want = "0"
			for range 16 {
				want = "[" + want + ", " + want + "]"
			}
		case "quote_work":
			quoted := `"` + strings.Repeat("a", 65536) + `"`
			want = "[" + strings.Repeat(quoted+", ", 4) + quoted + "]"
		default:
			panic("unexpected checked fault fixture: " + name)
		}
		got := value(gs, "out")
		require(got == want, "%s unexpected bytes", name)
		if len(got) < 20 {
			fmt.Printf("%s: Go succeeds with %q; reached [1, 2]\n", name, got)
		} else {
			fmt.Printf("%s: Go succeeds with %d bytes (sha256 %x); reached [1, 2]\n", name, len(got), sha256.Sum256([]byte(got)))
		}
	}
}
