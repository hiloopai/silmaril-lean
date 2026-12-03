// Check pinned Starlark-Go fixed-precision fields on unchanged source and a bit grid.
package main

import (
	"bufio"
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"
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
	if len(value) < 128 {
		fmt.Printf("%s = %q\n", name, string(value))
	} else {
		fmt.Printf("%s exact bytes matched, length=%d\n", name, len(value))
	}
}

func checkSource(dir string) {
	maxFinite := new(big.Int).Lsh(big.NewInt((1<<53)-1), 971).String() + ".000000"
	for _, test := range []struct {
		source string
		values [][2]string
	}{
		{"shared", [][2]string{
			{"zero", "0.000000"}, {"negzero", "-0.000000"}, {"fraction", "1.250000"},
			{"negative", "-2.875000"}, {"tiny", "0.000000"}, {"subnormal", "0.000000"},
			{"near_half", "1.000001"}, {"ties", "0.007812|0.023438|-0.007812|-0.023438"},
			{"carry", "1.000000|-0.000000"}, {"power", "100000000000000000000.000000"},
			{"largest", maxFinite}, {"integer", "123456789012345677877719597056.000000"},
			{"named", "-0.125000"}, {"at_cap", strings.Repeat("a", 65528) + "1.250000"},
		}},
		{"special", [][2]string{{"pos", "+inf"}, {"neg", "-inf"}, {"nan_text", "nan"}, {"upper", "%F|+inf|-inf|nan"}}},
		{"coercion", [][2]string{{"finite", maxFinite}, {"round_down", maxFinite}, {"up", "+inf"}, {"negative", "-inf"}}},
		{"raw", [][2]string{{"out", "\xc31.250000"}}},
		{"oversized", [][2]string{{"out", "1.250000" + strings.Repeat("a", 65529)}}},
	} {
		globals, err := run(dir, test.source)
		require(err == nil, fmt.Sprintf("%s: %v", test.source, err))
		for _, pair := range test.values {
			observe(globals, pair[0], pair[1])
		}
		if test.source == "shared" || test.source == "oversized" {
			require(globals["events"].String() == "[1, 2]", "operand effects differed")
		}
		if test.source == "shared" {
			require(globals["modulo"] == starlark.True, "numeric modulo differed")
		}
	}

	for _, test := range []struct{ source, message string }{
		{"bad_type", "%f format requires float, not bool"},
		{"bad_string", "%f format requires float, not string"},
		{"upper_type", "%F format requires float, not NoneType"},
		{"missing", "key not found: x"},
		{"no_arg", "not enough arguments for format string"},
		{"first_field", "%f format requires float, not string"},
		{"late", "%f format requires float, not string"},
	} {
		reached, err := run(dir, test.source)
		require(err != nil && strings.Contains(err.Error(), test.message), fmt.Sprintf("%s: %v", test.source, err))
		require(reached["out"] == nil && reached["events"].String() == "[1, 2]", test.source+" reached effects differed")
		fmt.Printf("%s: %s, reached %s\n", test.source, err, reached["events"])
	}
}

func checkBits(dir string) {
	file, err := os.Create(filepath.Join(dir, "go-bits.txt"))
	if err != nil {
		panic(err)
	}
	defer file.Close()
	output := bufio.NewWriter(file)
	fractions := [...]uint64{0, 1, 2, 0x8000000000000, 0xffffffffffffe, 0xfffffffffffff, 0x4391054c77c08, 0x1b312d42acf7}
	for _, sign := range []uint64{0, 1 << 63} {
		for exp := uint64(0); exp < 2048; exp++ {
			for _, fraction := range fractions {
				bits := sign | exp<<52 | fraction
				var rendered [2]string
				for i, format := range [...]starlark.String{"%f", "%F"} {
					value, err := starlark.Binary(syntax.PERCENT, format, starlark.Float(math.Float64frombits(bits)))
					require(err == nil, fmt.Sprint(err))
					rendered[i] = string(value.(starlark.String))
				}
				if _, err := fmt.Fprintf(output, "%d %s %s\n", bits, rendered[0], rendered[1]); err != nil {
					panic(err)
				}
			}
		}
	}
	if err := output.Flush(); err != nil {
		panic(err)
	}
	fmt.Println("Observed both fixed fields on 32768 binary64 encodings")
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	checkSource(os.Args[1])
	checkBits(os.Args[1])
}
