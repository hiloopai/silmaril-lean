// Check pinned Go behavior on the same UTF-8 source used by Lean.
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
	require(ok && string(value) == want, fmt.Sprintf("%s differed: %v", name, globals[name]))
	if len(want) <= 32 {
		fmt.Printf("%s bytes=%x valid_utf8=%t\n", name, string(value), utf8.ValidString(string(value)))
	} else {
		fmt.Printf("%s exact bytes matched, length=%d\n", name, len(value))
	}
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	for _, tc := range []struct {
		source string
		values [][2]string
	}{
		{"shared", [][2]string{
			{"saved", "a雪bécTruedNone"}, {"manual", "{🙂} -23 🙂"}, {"scalar", "None True -12 é"},
			{"empty", ""}, {"exact", strings.Repeat("a", 65536)},
		}},
		{"quote", [][2]string{{"out", `"a\"b"`}}},
		{"go_fields", [][2]string{
			{"dotted", "literal"}, {"wrap", "wrapped"}, {"negative", "named"},
			{"escaped", "bang-first"},
		}},
		{"raw", [][2]string{
			{"reassembled", "é"}, {"mixed", "Aé雪\xc3"}, {"invalid", "\xc3Z"},
			{"recovered", "é"}, {"raw_keyword", "\xa9"},
		}},
		{"too_large", [][2]string{{"out", strings.Repeat("a", 65536) + "z"}}},
		{"unicode_repr", [][2]string{{"out", `"é"`}}},
		{"aggregate", [][2]string{{"out", "[None]"}}},
	} {
		globals, err := run(dir, tc.source)
		require(err == nil, fmt.Sprintf("%s: %v", tc.source, err))
		for _, output := range tc.values {
			observe(globals, output[0], output[1])
		}
		switch tc.source {
		case "shared":
			require(globals["events"].String() == "[1, 2, 3, 4]", "saved argument order differed")
		case "raw":
			require(globals["ok"] == starlark.True, "raw type or length differed")
		case "too_large", "unicode_repr", "aggregate":
			require(globals["events"].String() == "[1, 2]", tc.source+" reached effects differed")
		}
	}

	for _, tc := range []struct{ source, message, effects string }{
		{"auto_then_manual", "cannot switch from automatic", "[1, 2]"},
		{"manual_then_auto", "cannot switch from manual", "[1, 2]"},
		{"index", "tuple index out of range", "[1, 2]"},
		{"nonempty_spec", "format spec features not supported", "[1, 2]"},
		{"spec", "format spec features not supported", "[1, 2]"},
		{"ascii_conversion", "unknown conversion \"a\"", "[1, 2]"},
		{"empty_conversion", "unknown conversion \"\"", "[1, 2]"},
		{"attribute", "attribute syntax", "[1, 2]"},
		{"element", "element syntax", "[1, 2]"},
		{"nested", "nested replacement fields", "[1, 2]"},
		{"unmatched_open", "unmatched '{'", "[1, 2]"},
		{"single_close", "single '}'", "[1, 2]"},
		{"priority", "keyword missing not found", "[1, 2, 3, 4, 5]"},
		{"late_error", "keyword missing not found", "[1, 2]"},
		{"spread", "argument after * must be iterable", "[1, 2]"},
	} {
		reached, err := run(dir, tc.source)
		require(err != nil && strings.Contains(err.Error(), tc.message), fmt.Sprintf("%s: %v", tc.source, err))
		require(reached["out"] == nil && reached["events"].String() == tc.effects, tc.source+" effects differed")
		fmt.Printf("%s: %s, reached %s\n", tc.source, err, tc.effects)
	}
}
