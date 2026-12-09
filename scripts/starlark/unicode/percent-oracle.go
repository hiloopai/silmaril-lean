// Check pinned Starlark-Go on the unchanged percent-format fixtures.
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
			{"single", "é"}, {"multiple", "a=雪 n=-10 i=12 o=-11 x=-ff X=FF % None"},
			{"big", "10000000000000000"}, {"empty", "%"}, {"scalar", "True"},
			{"mapped", "雪 4 雪"}, {"unused_map", "%"},
			{"at_cap", `aa"` + strings.Repeat(`\u200b`, 10922) + `"`},
		}},
		{"raw", [][2]string{
			{"reassembled", "é"}, {"raw", "\xc3Z"}, {"quoted", `"\xc3Z"`},
			{"from_template", "\xa9\xc3"}, {"by_raw_key", "\xc3"},
		}},
		{"quotes", [][2]string{{"out", `"é"`}}},
		{"mapped_percent", [][2]string{{"out", "%"}}},
		{"char_conversion", [][2]string{{"out", "A"}}},
		{"float_conversion", [][2]string{{"out", "2.000000"}}},
		{"aggregate", [][2]string{{"out", "(1, 2)"}}},
		{"oversize", [][2]string{{"out", `"` + strings.Repeat(`\u200b`, 10923) + `"`}}},
	} {
		globals, err := run(dir, test.source)
		require(err == nil, fmt.Sprintf("%s: %v", test.source, err))
		for _, pair := range test.values {
			observe(globals, pair[0], pair[1])
		}
		switch test.source {
		case "shared":
			require(globals["num"].String() == "2" && globals["float_mod"] == starlark.True, "numeric modulo differed")
			require(globals["events"].String() == "[1, 2, 3, 4]", "operand order differed")
		case "raw":
			require(globals["ok"] == starlark.True, "raw string type or byte length differed")
		case "oversize", "aggregate", "char_conversion", "float_conversion":
			require(globals["events"].String() == "[1, 2]", test.source+" reached effects differed")
		}
	}
	for _, test := range []struct{ source, message, trace string }{
		{"empty_old", "not enough arguments", "[1, 2]"},
		{"incomplete", "incomplete format", "[1, 2]"},
		{"unknown_missing", "not enough arguments", "[1, 2]"},
		{"unknown", "unknown conversion %q", "[1, 2]"},
		{"width", "unknown conversion %0", "[1, 2]"},
		{"flags", "unknown conversion %+", "[1, 2]"},
		{"literal_extra", "too many arguments", "[1, 2]"},
		{"tuple_extra", "too many arguments", "[1, 2]"},
		{"incomplete_key", "incomplete format key", "[1, 2]"},
		{"mapping_type", "format requires a mapping", "[1, 2]"},
		{"missing_key", "key not found: x", "[1, 2]"},
		{"key_without_conversion", "incomplete format", "[1, 2]"},
		{"mapping_advances", "not enough arguments", "[1, 2]"},
		{"integer_bool", "%d format requires integer: cannot convert bool to int", "[1, 2]"},
		{"late_unknown", "unknown conversion %q", "[1, 2]"},
		{"left_fault", "not enough arguments", "[1]"},
	} {
		reached, err := run(dir, test.source)
		require(err != nil && strings.Contains(err.Error(), test.message), fmt.Sprintf("%s: %v", test.source, err))
		require(reached["out"] == nil && reached["events"].String() == test.trace, test.source+" reached effects differed")
		fmt.Printf("%s: %s, reached %s\n", test.source, err, test.trace)
	}
}
