// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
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

func read(path string) string {
	b, err := os.ReadFile(path)
	require(err == nil, "%s: %v", path, err)
	return string(b)
}

func text(value starlark.Value) string {
	s, ok := starlark.AsString(value)
	require(ok, "not a string: %v", value)
	return s
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 3,
		"expected Go 1.25.14, a fixture directory, and the Starlark source path")
	dir, source := os.Args[1], read(os.Args[2])
	thread := &starlark.Thread{Name: "ordered-set"}
	_, disabled := starlark.ExecFileOptions(&syntax.FileOptions{}, thread, "ordered-set.star", source, nil)
	require(disabled != nil && strings.Contains(disabled.Error(), "does not support sets"), "zero options: %v", disabled)
	fmt.Printf("zero options reject the universal: %v\n", disabled)
	legacy, err := starlark.ExecFile(thread, "ordered-set.star", source, nil)
	require(err == nil && text(legacy["nested"]) != "", "legacy default: %v", err)
	fmt.Println("legacy ExecFile default admits the universal")
	gs, err := starlark.ExecFileOptions(&syntax.FileOptions{Set: true}, thread, "ordered-set.star", source, nil)
	require(err == nil, "%v", err)
	for _, name := range []string{"empty", "initial", "removed", "absent", "restored", "grown"} {
		snapshot, ok := gs[name].(starlark.Tuple)
		require(ok && len(snapshot) == 3, "bad snapshot: %s", name)
		members, ok := snapshot[0].(*starlark.List)
		require(ok, "bad member observation: %s", name)
		var parts []string
		for i := 0; i < members.Len(); i++ {
			parts = append(parts, text(members.Index(i)))
		}
		require(strings.Join(parts, "\n") == read(filepath.Join(dir, name+".members")), "%s storage order differs", name)
		want := "set([" + strings.Join(parts, ", ") + "])"
		require(text(snapshot[1]) == want && text(snapshot[2]) == want, "%s Go wrapper differs", name)
		fmt.Printf("%s: ordered member bytes match; Go str/repr = %s\n", name, want)
	}

	const s = `set([(None,), ("雪",)])`
	for _, item := range [][2]string{
		{"nested", `{"x": [(` + s + `,), ` + s + `]}`},
		{"percent", s + `|set([])`},
		{"brace", s + `|` + s + `|` + s},
	} {
		got := text(gs[item[0]])
		require(got == item[1], "%s: got %q, want %q", item[0], got, item[1])
		fmt.Printf("Go-only %s: %s\n", item[0], got)
	}
	for _, item := range [][2]string{
		{"unhashable", "add: unhashable type: list"},
		{"deep_equal", "add: comparison exceeded maximum recursion depth"},
	} {
		events := starlark.NewList(nil)
		_, err := starlark.Call(thread, gs[item[0]], starlark.Tuple{events}, nil)
		require(err != nil && err.Error() == item[1] && events.String() == "[1]",
			"%s: %v, effects=%v", item[0], err, events)
		fmt.Printf("Go %s: %v; reached %s\n", item[0], err, events)
	}
}
