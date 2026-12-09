// Check all four pinned Go bound conversions and emit nonidentity scalar targets.
package main

import (
	"bufio"
	"fmt"
	"os"
	"runtime"
	"unicode"
	"unicode/utf8"

	"go.starlark.net/starlark"
)

func main() {
	if runtime.Version() != "go1.25.14" || unicode.Version != "15.0.0" {
		panic(fmt.Sprintf("expected Go 1.25.14 with Unicode 15.0.0, got %s with Unicode %s",
			runtime.Version(), unicode.Version))
	}
	thread := &starlark.Thread{Name: "simple case mapping oracle"}
	names := [...]string{"lower", "upper", "capitalize", "title"}
	out := bufio.NewWriter(os.Stdout)
	for r := rune(0); r <= unicode.MaxRune; r++ {
		if !utf8.ValidRune(r) {
			continue
		}
		lower, upper, title := unicode.ToLower(r), unicode.ToUpper(r), unicode.ToTitle(r)
		expected := [...]rune{lower, upper, title, title}
		receiver := starlark.String(string(r))
		for i, name := range names {
			method, err := receiver.Attr(name)
			if err != nil {
				panic(err)
			}
			value, err := starlark.Call(thread, method, nil, nil)
			if err != nil {
				panic(err)
			}
			target, ok := value.(starlark.String)
			if !ok || string(target) != string(expected[i]) {
				panic(fmt.Sprintf("%s at U+%04X: got %v, want %q", name, r, value, expected[i]))
			}
		}
		if lower != r || upper != r || title != r {
			if _, err := fmt.Fprintf(out, "%d %d %d %d\n", r, lower, upper, title); err != nil {
				panic(err)
			}
		}
	}
	if err := out.Flush(); err != nil {
		panic(err)
	}
}
