// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"

	"go.starlark.net/starlark"
)

func require(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func checked(err error) { require(err == nil, "%v", err) }

func read(dir, name string) string {
	b, err := os.ReadFile(filepath.Join(dir, name))
	checked(err)
	return string(b)
}

func exec(name, source string, printer func(*starlark.Thread, string)) (starlark.StringDict, error) {
	return starlark.ExecFile(&starlark.Thread{Name: name, Print: printer}, name, source, nil)
}

func stringValue(globals starlark.StringDict, name string) string {
	s, ok := starlark.AsString(globals[name])
	require(ok, "%s not a string: %v", name, globals[name])
	return s
}

func effects(gs starlark.StringDict, want string) {
	got := gs["events"]
	require(got != nil && got.String() == want, "expected effects %s, got %v", want, got)
}

func sourceControls(dir string) {
	gs, err := exec("success.star", read(dir, "success.star"), nil)
	checked(err)
	effects(gs, "[1, 2, 3, 4]")
	for _, name := range strings.Fields(read(dir, "values.txt")) {
		require(stringValue(gs, name) == read(dir, name+".bytes"), "%s differs from checked bytes", name)
		fmt.Printf("%s: %d byte(s) match\n", name, len(stringValue(gs, name)))
	}
	for _, line := range strings.Split(strings.TrimSpace(read(dir, "faults.txt")), "\n") {
		name, message, ok := strings.Cut(line, "\t")
		require(ok, "invalid fault row %q", line)
		gs, err := exec(name+".star", read(dir, name+".star"), nil)
		effects(gs, "[1, 2]")
		if message == "oversize" {
			checked(err)
			require(stringValue(gs, "out") == strings.Repeat("a", 65534)+"1.0", "%s wrong bytes", name)
			fmt.Printf("%s: Go returns 65,537 bytes; reached [1, 2]\n", name)
		} else {
			require(err != nil && err.Error() == message && gs["out"] == nil, "%s: %v, %v", name, err, gs["out"])
			fmt.Printf("%s: %s; reached [1, 2]\n", name, message)
		}
	}
}

func boundaryWords() []uint64 {
	const maxFinite = 0x7fefffffffffffff
	const sign = uint64(1) << 63
	seen := map[uint64]bool{}
	add := func(word uint64) {
		if word <= maxFinite {
			seen[word], seen[word|sign] = true, true
		}
	}
	for _, word := range []uint64{0, 1, 2, 3, 0x000fffffffffffff, maxFinite - 1, maxFinite} {
		add(word)
	}
	for _, field := range []uint64{1, 2, 3, 31, 511, 512, 1022, 1023, 1024, 1075, 1076, 1536, 2045, 2046} {
		for _, word := range []uint64{(field << 52) - 1, field << 52, (field << 52) + 1} {
			add(word)
		}
	}
	for _, power := range []int{-323, -310, -309, -308, -100, -10, -6, -5, -4, -3, 0, 4, 5, 6, 7, 15, 16, 22, 23, 100, 307, 308} {
		f, err := strconv.ParseFloat("1e"+strconv.Itoa(power), 64)
		checked(err)
		center := math.Float64bits(f)
		for word := center - 2; word <= center+2; word++ {
			add(word)
		}
	}
	for _, tie := range []float64{1.00000762939453125, 1.00002288818359375} {
		add(math.Float64bits(tie))
	}
	words := make([]uint64, 0, len(seen))
	for word := range seen {
		words = append(words, word)
	}
	slices.Sort(words)
	return words
}

func boundaryControls(dir string) {
	body := read(dir, "body.star")
	names := strings.Fields(read(dir, "globals.txt"))
	file, err := os.Create(filepath.Join(dir, "words.tsv"))
	checked(err)
	out := bufio.NewWriter(file)
	writeCase := func(word, expr string) {
		source := "x = " + expr + "\n" + body
		gs, err := exec("word.star", source, nil)
		checked(err)
		x, ok := gs["x"].(starlark.Float)
		require(ok, "not a float: %q", expr)
		if word == "nan" {
			require(math.IsNaN(float64(x)), "not a NaN: %s", expr)
		} else {
			require(strconv.FormatUint(math.Float64bits(float64(x)), 10) == word, "changed word for %s", expr)
		}
		lower, upper := stringValue(gs, "low"), stringValue(gs, "up")
		for _, name := range []string{"as_str", "as_repr", "as_s", "as_r"} {
			require(stringValue(gs, name) == lower, "%q: %s differs from %%g", expr, name)
		}
		require(stringValue(gs, "fields") == lower+"|"+lower+"|"+lower, "%q: format differs from %%g", expr)
		require(upper == strings.Replace(lower, "e", "E", 1), "%q: unexpected %%G difference", expr)
		prints := []string{}
		_, err = exec("print.star", "x = "+expr+"\nprint(x, x, sep='|')\n", func(_ *starlark.Thread, text string) {
			prints = append(prints, text)
		})
		checked(err)
		require(slices.Equal(prints, []string{lower + "|" + lower}), "%q: print differs from %%g: %v", expr, prints)
		_, err = fmt.Fprintf(out, "%s\t%s", word, expr)
		checked(err)
		for _, name := range names {
			_, err = fmt.Fprintf(out, "\t%s", stringValue(gs, name))
			checked(err)
		}
		checked(out.WriteByte('\n'))
	}
	words := boundaryWords()
	for _, word := range words {
		expr := strconv.FormatFloat(math.Float64frombits(word), 'g', -1, 64)
		if !strings.ContainsAny(expr, ".e") {
			expr += ".0"
		}
		writeCase(strconv.FormatUint(word, 10), expr)
	}
	writeCase("9218868437227405312", "1e308 * 1e308")
	writeCase("18442240474082181120", "-(1e308 * 1e308)")
	writeCase("nan", "(1e308 * 1e308) - (1e308 * 1e308)")
	writeCase("nan", "-((1e308 * 1e308) - (1e308 * 1e308))")
	checked(out.Flush())
	checked(file.Close())
	fmt.Printf("Observed %d finite words and four nonfinite source cases, including Go-only print\n", len(words))
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2, "expected Go 1.25.14 and a fixture directory")
	sourceControls(os.Args[1])
	boundaryControls(os.Args[1])
}
