// Compare exact Starlark-Go scientific fields with Lean's source and encoded-operand controls.
package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func require(ok bool, message string) {
	if !ok {
		panic(message)
	}
}

func run(dir, name string) (starlark.StringDict, error) {
	_, program, err := starlark.SourceProgram(filepath.Join(dir, name+".star"), nil, func(string) bool { return false })
	if err != nil {
		panic(err)
	}
	return program.Init(&starlark.Thread{Name: name}, nil)
}

func checkSource(dir string) {
	for _, test := range []struct {
		source  string
		globals []string
	}{
		{"finite", []string{"zeros", "extremes", "ties", "carry", "coerce", "raw", "named", "at_cap"}},
		{"special", []string{"special", "threshold", "wide"}},
	} {
		globals, err := run(dir, test.source)
		require(err == nil, fmt.Sprintf("%s: %v", test.source, err))
		for _, name := range test.globals {
			want, err := os.ReadFile(filepath.Join(dir, test.source+"."+name+".bytes"))
			if err != nil {
				panic(err)
			}
			got, ok := globals[name].(starlark.String)
			require(ok && string(got) == string(want), fmt.Sprintf("%s.%s exact bytes differed", test.source, name))
			fmt.Printf("%s.%s: %d exact bytes\n", test.source, name, len(got))
		}
		if test.source == "finite" {
			require(globals["events"].String() == "[1, 2]", "named lookup effects differed")
		}
	}
	for _, test := range []struct{ source, message string }{
		{"bad_type", "%e format requires float, not bool"},
		{"upper_type", "%E format requires float, not NoneType"},
		{"missing", "key not found: x"},
		{"no_arg", "not enough arguments for format string"},
		{"surplus", "too many arguments for format string"},
		{"first_field", "%e format requires float, not string"},
		{"flags", "unknown conversion %+"},
		{"late", "%e format requires float, not string"},
	} {
		reached, err := run(dir, test.source)
		require(err != nil && strings.Contains(err.Error(), test.message), fmt.Sprintf("%s: %v", test.source, err))
		require(reached["out"] == nil && reached["events"].String() == "[1, 2]", test.source+" reached effects differed")
		fmt.Printf("%s: %s, reached %s\n", test.source, err, reached["events"])
	}
	// The byte cap and exclusion of shortest modes are checked profile limits, not Go errors.
	for _, test := range []struct{ source, want string }{
		{"oversized", "1.250000e+00" + strings.Repeat("a", 65525)},
		{"shortest_lower", "1.0"}, {"shortest_upper", "1.0"},
	} {
		globals, err := run(dir, test.source)
		require(err == nil && globals["out"] == starlark.String(test.want), test.source+" profile difference changed")
		require(globals["events"].String() == "[1, 2]", test.source+" reached effects differed")
		fmt.Printf("%s: Go succeeds (%d bytes)\n", test.source, len(test.want))
	}
}

func checkBits(dir string) {
	file, err := os.Create(filepath.Join(dir, "go-bits.txt"))
	if err != nil {
		panic(err)
	}
	defer file.Close()
	output := bufio.NewWriter(file)
	seen := make(map[uint64]bool)
	emit := func(bits uint64) {
		if seen[bits] {
			return
		}
		seen[bits] = true
		var rendered [2]string
		for i, format := range [...]starlark.String{"%e", "%E"} {
			value, err := starlark.Binary(syntax.PERCENT, format, starlark.Float(math.Float64frombits(bits)))
			require(err == nil, fmt.Sprint(err))
			rendered[i] = string(value.(starlark.String))
		}
		if _, err := fmt.Fprintf(output, "%d %s %s\n", bits, rendered[0], rendered[1]); err != nil {
			panic(err)
		}
	}
	fractions := [...]uint64{0, 1, 2, 0x8000000000000, 0xffffffffffffe, 0xfffffffffffff, 0x4391054c77c08, 0x1b312d42acf7}
	for _, sign := range []uint64{0, 1 << 63} {
		for exp := uint64(0); exp < 2048; exp++ {
			for _, fraction := range fractions {
				emit(sign | exp<<52 | fraction)
			}
		}
		around := func(v float64) {
			bits := math.Float64bits(v)
			for _, b := range []uint64{bits - 1, bits, bits + 1} {
				emit(sign | b)
			}
		}
		for exp := -323; exp <= 308; exp++ {
			v, err := strconv.ParseFloat(fmt.Sprintf("1e%d", exp), 64)
			require(err == nil, fmt.Sprint(err))
			around(v)
			v, err = strconv.ParseFloat(fmt.Sprintf("9.9999995e%d", exp), 64)
			require(err == nil || exp == 308, fmt.Sprint(err))
			if err == nil {
				around(v)
			}
		}
		for _, v := range []float64{1.0078125, 1.0234375, 10078125.0, 10234375.0, 9999999.5} {
			around(v)
		}
	}
	// A deterministic full-word sample, independent of the fraction grid.
	word := uint64(0x9e3779b97f4a7c15)
	for range 8192 {
		word = word*6364136223846793005 + 1442695040888963407
		emit(word)
	}
	if err := output.Flush(); err != nil {
		panic(err)
	}
	fmt.Printf("Observed both scientific fields on %d distinct binary64 encodings\n", len(seen))
}

func main() {
	require(runtime.Version() == "go1.25.14", "expected pinned Go 1.25.14")
	require(len(os.Args) == 2, "expected a fixture directory")
	checkSource(os.Args[1])
	checkBits(os.Args[1])
}
