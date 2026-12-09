// Check pinned Go on unchanged percent fixtures and a grid of binary64 encodings.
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
	largest := new(big.Int).Lsh(big.NewInt((1<<53)-1), 971).String()
	for _, test := range []struct {
		source string
		values [][2]string
	}{
		{"shared", [][2]string{
			{"zero", "0|0"}, {"tiny", "0|0|0|0"}, {"fractions", "3|-3|0|0|1|-1"},
			{"edge", "9223372036854774784|9223372036854775808|-9223372036854775808|-9223372036854777856"},
			{"wide", "18446744073709551616|-18446744073709551616"}, {"largest", largest},
			{"named", "-2"}, {"at_cap", strings.Repeat("a", 65532) + "1234"},
		}},
		{"radix", [][2]string{
			{"all", "-11|ff|-FF|0"}, {"wide", "10000000000000000|-10000000000000000|1000000000000000000000"},
			{"named", "ABC"},
		}},
		{"raw", [][2]string{{"out", "\xc3FF"}}},
		{"oversized", [][2]string{{"out", strings.Repeat("a", 65533) + "1234"}}},
	} {
		globals, err := run(dir, test.source)
		require(err == nil, fmt.Sprintf("%s: %v", test.source, err))
		for _, pair := range test.values {
			observe(globals, pair[0], pair[1])
		}
		switch test.source {
		case "shared":
			require(globals["events"].String() == "[1, 2, 3, 4]", "operand order differed")
		case "radix", "oversized":
			require(globals["events"].String() == "[1, 2]", test.source+" operand effects differed")
		}
	}
	for _, test := range []struct{ source, message string }{
		{"infinity_d", "%d format requires integer: cannot convert float infinity to integer"},
		{"nan_i", "%i format requires integer: cannot convert float NaN to integer"},
		{"negative_infinity_o", "%o format requires integer: cannot convert float infinity to integer"},
		{"nan_x", "%x format requires integer: cannot convert float NaN to integer"},
		{"infinity_X", "%X format requires integer: cannot convert float infinity to integer"},
		{"named_nan", "%d format requires integer: cannot convert float NaN to integer"},
		{"missing_name", "key not found: x"},
		{"earlier_unknown", "unknown conversion %q"},
		{"nan_before_extra", "%d format requires integer: cannot convert float NaN to integer"},
		{"late_infinity", "%d format requires integer: cannot convert float infinity to integer"},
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
				integer, err := starlark.NumberToInt(starlark.Float(math.Float64frombits(bits)))
				var observed string
				if err == nil {
					observed = integer.String()
				} else {
					switch err.Error() {
					case "cannot convert float infinity to integer":
						observed = "infinity"
					case "cannot convert float NaN to integer":
						observed = "nan"
					default:
						panic(err)
					}
				}
				if _, err := fmt.Fprintf(output, "%d %s\n", bits, observed); err != nil {
					panic(err)
				}
			}
		}
	}
	if err := output.Flush(); err != nil {
		panic(err)
	}
	fmt.Println("Observed 32768 binary64 encodings through pinned NumberToInt")
}

func main() {
	require(len(os.Args) == 2, "expected a fixture directory")
	checkSource(os.Args[1])
	checkBits(os.Args[1])
}
