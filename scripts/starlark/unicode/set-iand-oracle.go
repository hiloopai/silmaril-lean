// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
	"bytes"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func require(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func read(path string) []byte {
	b, err := os.ReadFile(path)
	require(err == nil, "%s: %v", path, err)
	return b
}

func run(path string, opts *syntax.FileOptions) (starlark.StringDict, error) {
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-iand"}, path, read(path), nil)
}

func effects(globals starlark.StringDict, path string) {
	got := globals["events"]
	want := string(read(path))
	require(got != nil && got.String() == want, "%s effects: got %v, want %s", path, got, want)
}

func compare(value starlark.Value, path string) {
	got, ok := starlark.AsString(value)
	require(ok && bytes.Equal([]byte(got), read(path)), "%s: got %q (%v)", path, got, value)
	fmt.Printf("%s: %q matches\n", filepath.Base(path), got)
}

func rebind(closure starlark.Value, left, right *starlark.Set) *starlark.Set {
	value, err := starlark.Call(&starlark.Thread{Name: "named-set-iand"}, closure, starlark.Tuple{left, right}, nil)
	require(err == nil, "named &= failed: %v", err)
	tuple := value.(starlark.Tuple)
	result := tuple[0].(*starlark.Set)
	require(result != left && result != right && tuple[1] == left && tuple[2] == right, "expected fresh rebind preserving aliases: %v", tuple)
	return result
}

func hostControls(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	combine := globals["combine"]
	require(globals["alias"] == left && left != right && globals["current"] != left && globals["current"] != right,
		"source alias or result identity changed")
	leftText, rightText := left.String(), right.String()
	frozen := rebind(combine, left, right)
	self := rebind(combine, left, left)
	require(frozen.String() == "set([0, True, 1, 6])" && self.String() == leftText,
		"frozen inputs: wrong result")
	require(left.Insert(starlark.MakeInt(55)) != nil && right.Insert(starlark.MakeInt(55)) != nil &&
		frozen.Insert(starlark.MakeInt(55)) == nil && self.Insert(starlark.MakeInt(55)) == nil,
		"frozen inputs must stay frozen, but fresh result must be mutable")
	require(left.String() == leftText && right.String() == rightText, "frozen input was edited")
	fmt.Println("named &= rebinds over frozen operands, retaining both old aliases; fresh result is mutable")

	left, right = new(starlark.Set), new(starlark.Set)
	negZero, nan, otherNan := uint64(0x8000000000000000), uint64(0x7ff8000000000042), uint64(0x7ff8000000000084)
	require(left.Insert(starlark.Float(math.Float64frombits(nan))) == nil &&
		left.Insert(starlark.Float(math.Float64frombits(negZero))) == nil &&
		left.Insert(starlark.Float(7)) == nil && right.Insert(starlark.MakeInt(0)) == nil &&
		right.Insert(starlark.Float(math.Float64frombits(otherNan))) == nil &&
		right.Insert(starlark.MakeInt(7)) == nil && right.Insert(starlark.MakeInt(8)) == nil, "seed active sets")
	il, ir := left.Iterate(), right.Iterate()
	result, reverse := rebind(combine, left, right), rebind(combine, right, left)
	require(result.Len() == 3 && reverse.Len() == 3 && result.Insert(starlark.None) == nil,
		"active inputs must permit a fresh result")
	for _, operand := range []*starlark.Set{left, right} {
		e := operand.Insert(starlark.None)
		require(e != nil && e.Error() == "cannot insert into hash table during iteration", "lost existing guard: %v", e)
	}
	il.Done()
	ir.Done()
	require(left.Insert(starlark.None) == nil && right.Insert(starlark.None) == nil, "iterator leaked on return")
	forward, backward := result.Iterate(), reverse.Iterate()
	defer forward.Done()
	defer backward.Done()
	var value starlark.Value
	checkWord := func(iter starlark.Iterator, word uint64) {
		require(iter.Next(&value), "missing intersection member")
		f, ok := value.(starlark.Float)
		require(ok && math.Float64bits(float64(f)) == word, "expected right-hand word %x, got %v", word, value)
	}
	checkInt := func(iter starlark.Iterator, text string) {
		require(iter.Next(&value) && value.Type() == "int" && value.String() == text, "expected right-hand integer %s, got %v", text, value)
	}
	checkInt(forward, "0")
	checkWord(forward, otherNan)
	checkInt(forward, "7")
	checkWord(backward, nan)
	checkWord(backward, negZero)
	checkWord(backward, math.Float64bits(7))
	fmt.Println("active guards retained and exact right-hand order and representatives observed in both orientations")
	wide, empty := starlark.NewSet(1025), new(starlark.Set)
	for i := range 1025 {
		require(wide.Insert(starlark.MakeInt(i)) == nil, "seed wide")
	}
	require(rebind(combine, wide, empty).Len() == 0 && rebind(combine, empty, wide).Len() == 0 && rebind(combine, wide, wide).Len() == 1025,
		"uncapped Go named &= snapshots should succeed")
	fmt.Println("Go-only 1,025-member left/right/self snapshots all succeed")
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2, "expected Go 1.25.14 and a fixture directory")
	dir := os.Args[1]
	path := filepath.Join(dir, "success.star")
	_, err := run(path, &syntax.FileOptions{})
	require(err != nil && strings.Contains(err.Error(), "does not support sets"), "zero options: %v", err)
	enabled := &syntax.FileOptions{Set: true}
	globals, err := run(path, enabled)
	require(err == nil, "%v", err)
	effects(globals, filepath.Join(dir, "success.events"))
	for _, name := range strings.Fields(string(read(filepath.Join(dir, "globals.txt")))) {
		compare(globals[name], filepath.Join(dir, name+".bytes"))
	}
	hostControls(globals)
	paths, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(paths) > 0, "fault fixtures: %v", err)
	for _, path := range paths {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		want := string(read(stem + ".set"))
		require(globals["left"] != nil && globals["left"].String() == want && globals["left"] == globals["alias"],
			"%s: wrong reached receiver/alias: %v", stem, globals["left"])
		require(globals["right"] != nil && globals["right"].String() == "set([0, False, True, 9.0, 1, 8])",
			"%s: right operand changed: %v", stem, globals["right"])
		effects(globals, stem+".events")
		if _, e := os.Stat(stem + ".go-out"); e == nil {
			require(err == nil && globals["after"].String() == "99", "%s: wider Go-only result: %v", stem, err)
			fmt.Printf("%s: wider Go-only success; checked profile refuses; ", filepath.Base(stem))
			compare(globals["out"], stem+".go-out")
			continue
		}
		diag := read(stem + ".diag")
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		fmt.Printf("%s: shared fault %q, effects %s\n", filepath.Base(stem), diag, read(stem+".events"))
	}
}
