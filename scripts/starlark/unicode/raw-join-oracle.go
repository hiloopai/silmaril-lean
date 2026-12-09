// Check byte-exact join on the same UTF-8 fixtures used by Lean.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"unicode/utf8"

	"go.starlark.net/starlark"
)

func require(ok bool, message string) {
	if !ok {
		panic(message)
	}
}

func run(dir, name string) (starlark.StringDict, error) {
	path := filepath.Join(dir, name+".star")
	_, program, err := starlark.SourceProgram(path, nil, func(string) bool { return false })
	if err != nil {
		panic(err)
	}
	// Keep reached globals observable and test mutation after iterator cleanup.
	return program.Init(&starlark.Thread{Name: name}, nil)
}

func observe(globals starlark.StringDict, name, want string) {
	value, ok := globals[name].(starlark.String)
	require(ok && string(value) == want, name+" bytes differed")
	if len(want) <= 32 {
		fmt.Printf("%s bytes=%x valid_utf8=%t\n", name, string(value), utf8.ValidString(string(value)))
	} else {
		fmt.Printf("%s exact bytes matched, length=%d last=%02x\n", name, len(value), value[len(value)-1])
	}
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	globals, err := run(dir, "results")
	if err != nil {
		panic(err)
	}
	for _, tc := range []struct{ name, want string }{
		{"reassembled", "é"}, {"mixed", "Aé🙂雪z"}, {"recovered", "é"},
		{"invalid", "A\xc3z"}, {"reused", "LA\xc3zR"}, {"mixed_invalid", "\xa9雪\xc3"}, {"empty", ""},
		{"singleton", "\xc3"}, {"saved", "éz"}, {"guarded", "éz"},
		{"at_cap", strings.Repeat("a", 65535) + "\xc3"},
	} {
		observe(globals, tc.name, tc.want)
	}
	require(globals["ok"] == starlark.True, "language type or length differed")

	for _, tc := range []struct{ name, message, effects string }{
		{"type", "join: in list, want string, got bool", "[1, 2, 3]"},
		{"keyword", "join: unexpected keyword arguments", "[1, 2, 3, 4]"},
		{"arity", "join: got 2 arguments, want 1", "[1, 2, 3]"},
		{"iterable", "got string, want iterable", "[1, 2]"},
	} {
		reached, err := run(dir, tc.name)
		require(err != nil && strings.Contains(err.Error(), tc.message), fmt.Sprintf("%s: %v", tc.name, err))
		require(reached["out"] == nil && reached["events"].String() == tc.effects, tc.name+" reached state differed")
		if tc.name == "type" {
			parts := reached["pieces"].(*starlark.List)
			require(parts.Index(1) == starlark.String("\xc3"), "reached source edit differed")
			require(parts.Append(starlark.None) == nil, "join retained the list iterator guard")
		}
		fmt.Printf("%s: %s, reached %s\n", tc.name, err, tc.effects)
	}

	oversized, err := run(dir, "size")
	require(err == nil && oversized["events"].String() == "[1, 2]", "Go size control differed")
	observe(oversized, "out", strings.Repeat("a", 65536)+"\xc3")
}
