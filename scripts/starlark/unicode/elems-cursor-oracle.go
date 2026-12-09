// Observe the same byte-view consumer fixtures with pinned Starlark-Go.
package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"go.starlark.net/starlark"
)

func require(ok bool, message string) {
	if !ok {
		panic(message)
	}
}

func list(globals starlark.StringDict, name string) *starlark.List {
	result, ok := globals[name].(*starlark.List)
	require(ok, "missing list "+name)
	return result
}

func fragments(list *starlark.List) []byte {
	result := make([]byte, list.Len())
	for i := range result {
		fragment, ok := list.Index(i).(starlark.String)
		require(ok && len(fragment) == 1, "expected a one-byte string")
		result[i] = fragment[0]
	}
	return result
}

func run(dir, name string) (starlark.StringDict, error) {
	path := filepath.Join(dir, name+".star")
	_, program, err := starlark.SourceProgram(path, nil, func(string) bool { return false })
	if err != nil {
		panic(err)
	}
	// Init exposes the reached globals and leaves the outer list mutable.
	return program.Init(&starlark.Thread{Name: name}, nil)
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	globals, err := run(dir, "iteration")
	if err != nil {
		panic(err)
	}
	want := []byte("Aé🙂z")
	for _, name := range []string{"first", "second", "spread", "extended", "augmented", "keys"} {
		got := fragments(list(globals, name))
		require(bytes.Equal(got, want), name+" byte order differed")
		fmt.Printf("%s bytes=%x\n", name, got)
	}
	require(bytes.Equal(fragments(list(globals, "nested")), bytes.Repeat(want, 2)), "nested byte order differed")
	require(bytes.Equal(fragments(list(globals, "unpacked")), []byte("é")), "unpacked bytes differed")
	require(list(globals, "empty").Len() == 0, "empty view yielded")
	require(bytes.Equal(fragments(list(globals, "interleaved")), []byte("é")), "nested cursors shared an offset")
	require(globals["picked"] == starlark.String("\xc3") && globals["updated"] == starlark.String("\xa9"),
		"early return or dictionary pair changed the bytes")
	require(globals["ok"] == starlark.True && list(globals, "held").String() == "[1, 2]",
		"quantifiers, ASCII join or guard cleanup differed")

	for _, tc := range []struct {
		name, fragment, events string
	}{
		{"unpack-short", "too few values to unpack (got 1, want 2)", `["\xc3"]`},
		{"unpack-long", "too many values to unpack (got 4, want 2)", `["🙂".elems()]`},
		{"arity", "function take accepts 1 positional argument (2 given)", `["é".elems()]`},
		{"mapping", "argument after ** must be a mapping, not int", `["é".elems(), 9]`},
		{"plain", "argument after * must be iterable, not string", `["é"]`},
		{"update", "dictionary update sequence element #0 is not iterable (string)", `["é".elems()]`},
	} {
		reached, err := run(dir, tc.name)
		require(err != nil && strings.Contains(err.Error(), tc.fragment), fmt.Sprintf("%s: %v", tc.name, err))
		require(reached["out"] == nil && list(reached, "events").String() == tc.events, tc.name+" reached state differed")
		switch tc.name {
		case "unpack-short":
			require(list(reached, "target").String() == `["\xc3", "y", "z"]`, "partial write differed")
			require(list(reached, "guarded").Append(starlark.MakeInt(2)) == nil, "failed loop retained a guard")
		case "unpack-long":
			require(reached["a"] == nil && reached["b"] == nil, "failed arity wrote an unpack target")
		}
		fmt.Printf("%s: %s, reached %s\n", tc.name, err, tc.events)
	}

	joined, err := run(dir, "join")
	require(err == nil && joined["out"] == starlark.String("é"), "Go join must preserve and recombine the fragments")
	fmt.Printf("join reassembly: Go result %s\n", joined["out"])
}
