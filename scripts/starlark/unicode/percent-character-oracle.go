// Check exact %c bytes and first faults on Lean's unchanged UTF-8 sources.
package main

import (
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
		fmt.Printf("%s bytes=%x\n", name, string(value))
	} else {
		fmt.Printf("%s exact bytes matched, length=%d\n", name, len(value))
	}
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	for _, test := range []struct {
		source string
		values [][2]string
	}{
		{"shared", [][2]string{
			{"ascii", "A"}, {"paired", "é/🙂"}, {"named", "é:🙂"},
			{"boundaries", string([]rune{0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF})},
			{"replacement", "�/�"}, {"at_cap", strings.Repeat("a", 65532) + "🙂"},
		}},
		{"surrogate", [][2]string{{"out", "��"}}},
		{"raw", [][2]string{
			{"single", "��"}, {"recovered", "é"}, {"raw_named", "�"}, {"raw_result", "\xa9�"},
		}},
		{"oversized", [][2]string{{"out", strings.Repeat("a", 65533) + "🙂"}}},
	} {
		globals, err := run(dir, test.source)
		require(err == nil, fmt.Sprintf("%s: %v", test.source, err))
		for _, pair := range test.values {
			observe(globals, pair[0], pair[1])
		}
		switch test.source {
		case "shared":
			require(globals["numeric"].String() == "2", "numeric modulo differed")
			require(globals["events"].String() == "[1, 2, 3, 4]", "operand order differed")
		case "oversized":
			require(globals["events"].String() == "[1, 2]", "oversized operand effects differed")
		}
	}
	for _, test := range []struct{ source, message string }{
		{"negative", "%c format requires a valid Unicode code point, got -1"},
		{"past_max", "%c format requires a valid Unicode code point, got 1114112"},
		{"bignum", "%c format requires a valid Unicode code point, got 18446744073709551616"},
		{"bool", "%c format requires int or single-character string, not bool"},
		{"float", "%c format requires int or single-character string, not float"},
		{"empty", "%c format requires a single-character string"},
		{"two_scalars", "%c format requires a single-character string"},
		{"two_raw_bytes", "%c format requires a single-character string"},
		{"scalar_with_raw_tail", "%c format requires a single-character string"},
		{"no_arg", "not enough arguments for format string"},
		{"extra_arg", "too many arguments for format string"},
		{"missing_name", "key not found: x"},
		{"named_type", "%c format requires int or single-character string, not NoneType"},
		{"late_character", "%c format requires a single-character string"},
		{"first_character", "%c format requires a single-character string"},
	} {
		reached, err := run(dir, test.source)
		require(err != nil && strings.Contains(err.Error(), test.message), fmt.Sprintf("%s: %v", test.source, err))
		require(reached["out"] == nil && reached["events"].String() == "[1, 2]", test.source+" reached effects differed")
		fmt.Printf("%s: %s, reached %s\n", test.source, err, reached["events"])
	}
}
