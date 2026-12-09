// Write pinned Unicode casing observations and Go method outcomes for every scalar.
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

func scalarObservations(r rune) byte {
	var mask byte
	if 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' || unicode.SimpleFold(r) != r {
		mask |= 1
	}
	if unicode.ToLower(r) != r {
		mask |= 2
	}
	if unicode.ToUpper(r) != r {
		mask |= 4
	}
	switch {
	case 'A' <= r && r <= 'Z' || unicode.IsTitle(r):
		mask |= 1 << 3
	case unicode.IsLower(r):
		mask |= 2 << 3
	case unicode.IsUpper(r):
		mask |= 3 << 3
	}
	return mask
}

func boundOutcomes(thread *starlark.Thread, text string) byte {
	calls := [...]struct{ name, input string }{
		{"islower", text}, {"isupper", text}, {"istitle", text},
		{"islower", "a" + text}, {"isupper", "A" + text},
		{"istitle", "A" + text}, {"istitle", text + "B"}, {"istitle", "A" + text + "b"},
	}
	var mask byte
	for i, call := range calls {
		method, err := starlark.String(call.input).Attr(call.name)
		if err != nil {
			panic(err)
		}
		value, err := starlark.Call(thread, method, nil, nil)
		if err != nil {
			panic(err)
		}
		answer, ok := value.(starlark.Bool)
		if !ok {
			panic(fmt.Sprintf("%s at %q returned %v", call.name, call.input, value))
		}
		if answer {
			mask |= 1 << i
		}
	}
	return mask
}

func main() {
	if runtime.Version() != "go1.25.14" || unicode.Version != "15.0.0" {
		panic(fmt.Sprintf("expected Go 1.25.14 with Unicode 15.0.0, got %s with Unicode %s",
			runtime.Version(), unicode.Version))
	}
	thread := &starlark.Thread{Name: "casing predicate oracle"}
	out := bufio.NewWriter(os.Stdout)
	for r := rune(0); r <= unicode.MaxRune; r++ {
		if !utf8.ValidRune(r) {
			continue
		}
		if err := out.WriteByte(scalarObservations(r)); err != nil {
			panic(err)
		}
		if err := out.WriteByte(boundOutcomes(thread, string(r))); err != nil {
			panic(err)
		}
	}
	if err := out.Flush(); err != nil {
		panic(err)
	}
}
