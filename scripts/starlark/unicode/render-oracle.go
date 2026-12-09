// Check exact stock repr and str observations on the unchanged Lean fixtures.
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
	return program.Init(&starlark.Thread{Name: name}, nil)
}

func observe(globals starlark.StringDict, name, want string) {
	value, ok := globals[name].(starlark.String)
	require(ok && string(value) == want, name+" bytes differed")
	if len(value) < 64 {
		fmt.Printf("%s bytes=%x valid_utf8=%t\n", name, string(value), utf8.ValidString(string(value)))
	} else {
		fmt.Printf("%s exact bytes matched, length=%d\n", name, len(value))
	}
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	globals, err := run(dir, "success")
	require(err == nil, fmt.Sprint(err))
	for _, test := range [][2]string{
		{"quoted", `"\xa9Aé�\xc3"`}, {"copied", "\xa9Aé�\xc3"},
		{"unicode", `"é�"`}, {"plain", "é�"}, {"none_text", "None"},
		{"true_text", "True"}, {"false_text", "False"}, {"num", "29"},
		{"big", "-123456789012345678901234567890"}, {"repr_type", "string"}, {"str_type", "string"},
		{"at_cap", `"aa` + strings.Repeat(`\u200b`, 10922) + `"`},
		{"plain_at_cap", strings.Repeat("a", 65536)},
	} {
		observe(globals, test[0], test[1])
	}
	scoped, ok := globals["scoped"].(*starlark.List)
	require(ok && scoped.Len() == 3, "shadowing result shape")
	for i, want := range []starlark.String{"local repr x", "local str None", `"x"`} {
		require(scoped.Index(i) == want, "parameter shadowing or captured default differed")
	}
	shadowed, err := run(dir, "module_shadow")
	require(err == nil, fmt.Sprint(err))
	observe(shadowed, "result", "module repr 2")
	observe(shadowed, "other", "module str é")

	for _, test := range []struct{ source, message, trace string }{
		{"repr_missing", "repr: got 0 arguments, want 1", "[]"},
		{"str_missing", "str: got 0 arguments, want exactly 1", "[]"},
		{"repr_extra", "repr: got 2 arguments, want 1", "[1, 2]"},
		{"str_extra", "str: got 2 arguments, want exactly 1", "[1, 2]"},
		{"repr_keyword", "repr: unexpected keyword arguments", "[1, 2, 3]"},
		{"str_keyword", "str does not accept keyword arguments", "[1]"},
		{"bad_spread", "keywords must be strings", "[1, 2, 3]"},
	} {
		reached, err := run(dir, test.source)
		require(err != nil && strings.Contains(err.Error(), test.message), fmt.Sprintf("%s: %v", test.source, err))
		require(reached["out"] == nil && reached["events"].String() == test.trace, test.source+" reached effects differed")
		fmt.Printf("%s: %s, reached %s\n", test.source, err, test.trace)
	}

	for _, test := range [][2]string{
		{"cyclic", "[[...]]"}, {"float", "1.25"},
		{"oversize", `"` + strings.Repeat(`\u200b`, 10923) + `"`},
	} {
		reached, err := run(dir, test[0])
		require(err == nil && reached["events"].String() == "[1]", fmt.Sprintf("%s: %v", test[0], err))
		observe(reached, "out", test[1])
	}

	// This input is injected by a host, beyond the checked source construction bound.
	large := starlark.String(strings.Repeat("A", 65536) + "\xc3")
	result, err := starlark.Call(&starlark.Thread{Name: "host string"}, starlark.Universe["str"], starlark.Tuple{large}, nil)
	require(err == nil && result == large, "str changed the oversized host string")
	fmt.Println("str passed through a 65537-byte raw host string")
}
