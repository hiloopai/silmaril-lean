// Write one byte of classifier results per Unicode scalar in ascending order.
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
	thread := &starlark.Thread{Name: "character classifier oracle"}
	methods := [...]string{"isalpha", "isdigit", "isalnum"}
	out := bufio.NewWriter(os.Stdout)
	for r := rune(0); r <= unicode.MaxRune; r++ {
		if !utf8.ValidRune(r) {
			continue
		}
		letter, digit := unicode.IsLetter(r), unicode.IsDigit(r)
		expected := [...]bool{letter, digit, letter || digit}
		var mask byte
		for i, name := range methods {
			method, err := starlark.String(string(r)).Attr(name)
			if err != nil {
				panic(err)
			}
			value, err := starlark.Call(thread, method, nil, nil)
			if err != nil {
				panic(err)
			}
			got, ok := value.(starlark.Bool)
			if !ok || bool(got) != expected[i] {
				panic(fmt.Sprintf("%s at U+%04X: got %v, want %t", name, r, value, expected[i]))
			}
			if got {
				mask |= 1 << i
			}
		}
		if err := out.WriteByte(mask); err != nil {
			panic(err)
		}
	}
	if err := out.Flush(); err != nil {
		panic(err)
	}
}
