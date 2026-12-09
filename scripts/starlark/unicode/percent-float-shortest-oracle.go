// Observe Starlark general-format text, and separately probe exact Go parse midpoints.
package main

import (
	"bufio"
	"fmt"
	"math"
	"math/big"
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

func format(bits uint64, field string) string {
	value, err := starlark.Binary(syntax.PERCENT, starlark.String(field), starlark.Float(math.Float64frombits(bits)))
	require(err == nil, fmt.Sprint(err))
	return string(value.(starlark.String))
}

// Layout is only observed here. The Lean decimal selector has no layout API.
func checkSpelling() {
	for _, test := range []struct {
		bits uint64
		want string
	}{
		{0, "0.0"}, {1 << 63, "-0.0"}, {0x7ff0000000000000, "+inf"}, {0xfff0000000000000, "-inf"},
		{0x7ff0000000000001, "nan"}, {0xfff8000000000001, "nan"},
		{math.Float64bits(math.Nextafter(1e-4, 0)), "9.999999999999999e-05"},
		{math.Float64bits(1e-4), "0.0001"}, {math.Float64bits(math.Nextafter(1e-4, 1)), "0.00010000000000000002"},
		{math.Float64bits(math.Nextafter(1e6, 0)), "999999.9999999999"},
		{math.Float64bits(1e6), "1e+06"}, {math.Float64bits(math.Nextafter(1e6, math.Inf(1))), "1.0000000000000001e+06"},
		{math.Float64bits(1e-5), "1e-05"}, {math.Float64bits(1e5), "100000.0"},
		{math.Float64bits(1 + math.Ldexp(1, -17)), "1.0000076293945312"},
		{math.Float64bits(1 + math.Ldexp(3, -17)), "1.0000228881835938"},
		{1, "5e-324"}, {0x7fefffffffffffff, "1.7976931348623157e+308"},
	} {
		require(format(test.bits, "%g") == test.want, fmt.Sprintf("%%g %x: %s (want %s)", test.bits, format(test.bits, "%g"), test.want))
		wantUpper := strings.ReplaceAll(test.want, "e", "E")
		require(format(test.bits, "%G") == wantUpper, fmt.Sprintf("%%G %x: want %s", test.bits, wantUpper))
		fmt.Printf("%016x: %s | %s\n", test.bits, test.want, wantUpper)
	}
	globals, err := starlark.ExecFile(&starlark.Thread{}, "general.star", `
zero = "%g" % -0.0
named = "%(x)G" % {"x": 1000000}
integer = "%g" % 9007199254740993
wide = "%g|%G" % ((((1 << 500) << 500) << 100), -(((1 << 500) << 500) << 100))
`, nil)
	require(err == nil, fmt.Sprint(err))
	for key, want := range map[string]string{"zero": "-0.0", "named": "1E+06", "integer": "9.007199254740992e+15", "wide": "+inf|-inf"} {
		require(globals[key] == starlark.String(want), fmt.Sprintf("%s: want %s", key, want))
	}
	_, err = starlark.ExecFile(&starlark.Thread{}, "bad.star", `"%G%q" % (True, 1)`, nil)
	require(err != nil && strings.Contains(err.Error(), "%G format requires float, not bool"), fmt.Sprint(err))
	fmt.Println("Go source: signed zero, named field, integer rounding/overflow, and reached type fault matched")
}

func checkWords(dir string) {
	file, err := os.Create(filepath.Join(dir, "general-words.txt"))
	if err != nil {
		panic(err)
	}
	defer file.Close()
	writer := bufio.NewWriter(file)
	seen := make(map[uint64]bool)
	emit := func(bits uint64) {
		if seen[bits] {
			return
		}
		seen[bits] = true
		_, err := fmt.Fprintf(writer, "%d %s %s\n", bits, format(bits, "%g"), format(bits, "%G"))
		if err != nil {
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
		for exp := -323; exp <= 308; exp++ {
			value, err := strconv.ParseFloat(fmt.Sprintf("1e%d", exp), 64)
			require(err == nil, fmt.Sprint(err))
			bits := math.Float64bits(value)
			for _, word := range []uint64{bits - 1, bits, bits + 1} {
				emit(sign | word)
			}
		}
		for _, v := range []float64{1 + math.Ldexp(1, -17), 1 + math.Ldexp(3, -17)} {
			emit(sign | math.Float64bits(v))
		}
	}
	word := uint64(0x9e3779b97f4a7c15)
	for range 8192 {
		word = word*6364136223846793005 + 1442695040888963407
		emit(word)
	}
	if err := writer.Flush(); err != nil {
		panic(err)
	}
	fmt.Printf("Go emitted both fields on %d distinct words\n", len(seen))
}

// Exact (not already rounded binary64) dyadics, including the overflow tie.
func checkMidpoints(dir string) {
	file, err := os.Create(filepath.Join(dir, "general-midpoints.txt"))
	if err != nil {
		panic(err)
	}
	defer file.Close()
	for _, test := range []struct {
		mantissa uint64
		exponent int
		want     uint64
	}{
		{1, -1075, 0}, {3, -1075, 2}, {(1 << 53) - 1, -1075, 0x0010000000000000},
		{(1 << 54) - 1, -54, 0x3ff0000000000000}, {(1 << 53) + 1, -53, 0x3ff0000000000000},
		{(1 << 53) + 3, -53, 0x3ff0000000000002},
		{(1 << 54) - 4, 970, 0x7feffffffffffffe}, // exact second-largest finite
		{(1 << 54) - 3, 970, 0x7feffffffffffffe}, // even/odd finite midpoint
		{(1 << 54) - 2, 970, 0x7fefffffffffffff}, // exact largest finite
		{(1 << 54) - 1, 970, 0x7ff0000000000000}, // open upper endpoint
	} {
		coefficient := new(big.Int).SetUint64(test.mantissa)
		decimalExp := test.exponent
		if test.exponent < 0 {
			coefficient.Mul(coefficient, new(big.Int).Exp(big.NewInt(5), big.NewInt(int64(-test.exponent)), nil))
		} else {
			coefficient.Lsh(coefficient, uint(test.exponent))
			decimalExp = 0
		}
		for _, negative := range []bool{false, true} {
			text := fmt.Sprintf("%se%d", coefficient.String(), decimalExp)
			want := test.want
			if negative {
				text = "-" + text
				want |= 1 << 63
			}
			value, err := strconv.ParseFloat(text, 64)
			require(math.Float64bits(value) == want && (err == nil) == !math.IsInf(value, 0), fmt.Sprintf("midpoint %d*2^%d: %x %v", test.mantissa, test.exponent, math.Float64bits(value), err))
			if _, err := fmt.Fprintf(file, "%s %d\n", text, want); err != nil {
				panic(err)
			}
		}
	}
}

// Check unchanged source exported by the Lean frontend guards. The optional
// mode leaves the foundation's earlier encoded-operand oracle reproducible.
func checkCheckedSource(dir string) {
	read := func(name string) []byte {
		value, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			panic(err)
		}
		return value
	}
	run := func(name string) (starlark.StringDict, error) {
		path := filepath.Join(dir, name+".star")
		_, program, err := starlark.SourceProgram(path, nil, func(string) bool { return false })
		if err != nil {
			panic(err)
		}
		return program.Init(&starlark.Thread{Name: name}, nil)
	}
	checkEffects := func(name string, reached starlark.StringDict) {
		require(reached["events"] != nil && reached["events"].String() == "[1, 2]", name+" reached effects differed")
	}
	cache := make(map[string]starlark.StringDict)
	for _, row := range strings.Split(strings.TrimSpace(string(read("checked-values.txt"))), "\n") {
		name, global, ok := strings.Cut(row, " ")
		require(ok, "malformed value row: "+row)
		if cache[name] == nil {
			globals, err := run(name)
			require(err == nil, fmt.Sprintf("%s: %v", name, err))
			cache[name] = globals
		}
		got, ok := cache[name][global].(starlark.String)
		want := read(name + "." + global + ".bytes")
		require(ok && string(got) == string(want), name+"."+global+" bytes differed")
		fmt.Printf("%s.%s: %d exact bytes\n", name, global, len(want))
	}
	checkEffects("finite", cache["finite"])
	for _, row := range strings.Split(strings.TrimSpace(string(read("checked-faults.txt"))), "\n") {
		name, want, ok := strings.Cut(row, "\t")
		require(ok, "malformed fault row: "+row)
		reached, err := run(name)
		require(err != nil && err.Error() == want, fmt.Sprintf("%s: got %v, want %q", name, err, want))
		require(reached["out"] == nil, name+" assigned its output on fault")
		checkEffects(name, reached)
		fmt.Printf("%s: %s; reached [1, 2]\n", name, err)
	}
	globals, err := run("oversized")
	require(err == nil && globals["out"] == starlark.String("1E+06"+strings.Repeat("a", 65532)), "Go over-cap control changed")
	checkEffects("oversized", globals)
	fmt.Println("oversized: Go succeeds with 65537 bytes; reached [1, 2]")
}

func main() {
	require(runtime.Version() == "go1.25.14" && (len(os.Args) == 2 || len(os.Args) == 3 && os.Args[2] == "--checked-source"),
		"expected Go 1.25.14, a fixture directory, and optional --checked-source")
	checkSpelling()
	checkWords(os.Args[1])
	checkMidpoints(os.Args[1])
	if len(os.Args) == 3 {
		checkCheckedSource(os.Args[1])
	}
}
