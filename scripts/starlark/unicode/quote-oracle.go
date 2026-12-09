// Compare the pinned string format rule and its quote primitive on exact bytes.
package main

import (
	"bufio"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"unicode"
	"unicode/utf8"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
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

func checkSource(dir string) {
	globals, err := run(dir, "quote-results")
	require(err == nil, fmt.Sprint(err))
	for _, test := range [][2]string{
		{"quoted", `" \u00a0\u00ad́\u2028\ue000�\uffff𐀀😀\U0010ffff"`},
		{"raw", `"\xa9Aé�\xc3😀\xa9"`},
		{"reassembled", `"é"`},
		{"raw_output", "\xa9" + `"\xc3"`},
		{"empty", `""`},
		{"at_cap", `"` + strings.Repeat(`\u200b`, 10922) + `"xy`},
	} {
		value, ok := globals[test[0]].(starlark.String)
		require(ok && string(value) == test[1], test[0]+" bytes differed")
		if len(value) < 128 {
			fmt.Printf("%s bytes=%x\n", test[0], string(value))
		} else {
			fmt.Printf("%s exact bytes matched, length=%d\n", test[0], len(value))
		}
	}
	reached, err := run(dir, "quote-priority")
	require(err != nil && strings.Contains(err.Error(), "keyword missing not found"), fmt.Sprint(err))
	require(reached["out"] == nil && reached["events"].String() == "[1, 2, 3]", "priority effects differed")
	fmt.Printf("priority: %s, reached %s\n", err, reached["events"])
	oversized, err := run(dir, "quote-size")
	require(err == nil && oversized["events"].String() == "[1, 2]", "size effects differed")
	require(oversized["out"] == starlark.String(`"`+strings.Repeat(`\u200b`, 10923)+`"`), "oversized reference bytes differed")
	fmt.Println("Go produced the 65540-byte result rejected by the checked cap")
}

func writeVector(path string) {
	file, err := os.Create(path)
	if err != nil {
		panic(err)
	}
	defer file.Close()
	out := bufio.NewWriter(file)
	thread := &starlark.Thread{Name: "quote oracle"}
	format, err := starlark.String("{!r}").Attr("format")
	if err != nil {
		panic(err)
	}
	write := func(input string) {
		value, err := starlark.Call(thread, format, starlark.Tuple{starlark.String(input)}, nil)
		want := syntax.Quote(input, false)
		if err != nil || value != starlark.String(want) {
			panic(fmt.Sprintf("quote differed at %x: %v %v", input, value, err))
		}
		if len(want) > 255 {
			panic("one record exceeded the length byte")
		}
		if err := out.WriteByte(byte(len(want))); err != nil {
			panic(err)
		}
		if _, err := out.WriteString(want); err != nil {
			panic(err)
		}
	}
	for r := rune(0); r <= unicode.MaxRune; r++ {
		if utf8.ValidRune(r) {
			write(string(r))
		}
	}
	for pair := 0; pair < 65536; pair++ {
		write(string([]byte{byte(pair / 256), byte(pair % 256)}))
	}
	for _, input := range [][]byte{
		{239, 191, 189, 192, 175, 237, 160, 128, 240, 159, 65},
		{240, 128, 128, 128, 244, 144, 128, 128, 244, 143, 191, 191},
		{226, 128, 65, 240, 159, 152, 128, 128},
	} {
		write(string(input))
	}
	if err := out.Flush(); err != nil {
		panic(err)
	}
	fmt.Println("Quoted 1112064 Unicode scalars, 65536 byte pairs, and 3 malformed runs")
}

func main() {
	require(runtime.Version() == "go1.25.14" && unicode.Version == "15.0.0", "unexpected Go or Unicode version")
	require(len(os.Args) == 2, "expected a fixture directory")
	dir := os.Args[1]
	checkSource(dir)
	writeVector(filepath.Join(dir, "go-quotes.bin"))
}
