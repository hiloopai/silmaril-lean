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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-xor"}, path, read(path), nil)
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

func xor(left, right *starlark.Set) *starlark.Set {
	value, err := starlark.Binary(syntax.CIRCUMFLEX, left, right)
	set, ok := value.(*starlark.Set)
	require(err == nil && ok && set != left && set != right, "expected fresh set ^ result, got %v, %v", value, err)
	return set
}

func frozen(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	require(globals["alias"] == left && left != right, "operand alias identity changed")
	seen := map[*starlark.Set]bool{left: true, right: true}
	for _, name := range []string{"merged", "self", "copy", "empty", "other"} {
		s := globals[name].(*starlark.Set)
		require(!seen[s], "%s was not fresh", name)
		seen[s] = true
	}
	leftText, rightText := left.String(), right.String()
	for _, item := range []struct {
		arg  *starlark.Set
		want string
	}{
		{left, "set([])"},
		{right, "set([None, 7.0, 17, False, 9.0, 8])"},
	} {
		result := xor(left, item.arg)
		require(result != item.arg && result.String() == item.want, "frozen operands: got %v, want %s", result, item.want)
		require(result.Insert(starlark.MakeInt(55)) == nil, "result was not mutable")
	}
	require(left.String() == leftText && right.String() == rightText, "operands changed")
	fmt.Println("frozen inputs stay unchanged; both self and distinct results are fresh and mutable")
}

func hostControls() {
	left, right := new(starlark.Set), new(starlark.Set)
	a, b := uint64(0x7ff8000000000042), uint64(0x7ff8000000000084)
	negZero, seven := uint64(0x8000000000000000), uint64(0x401c000000000000)
	require(left.Insert(starlark.Float(math.Float64frombits(a))) == nil &&
		left.Insert(starlark.Float(math.Float64frombits(negZero))) == nil &&
		left.Insert(starlark.Float(math.Float64frombits(seven))) == nil &&
		right.Insert(starlark.MakeInt(0)) == nil && right.Insert(starlark.Float(math.Float64frombits(b))) == nil &&
		right.Insert(starlark.MakeInt(8)) == nil, "seed operands")
	disjoint := new(starlark.Set)
	require(disjoint.Insert(starlark.MakeInt(8)) == nil, "seed disjoint set")
	il, ir := left.Iterate(), right.Iterate()
	result, reverse, full := xor(left, right), xor(right, left), xor(left, disjoint)
	require(result.Len() == 2 && reverse.Len() == 2 && full.Len() == 4 && result.Insert(starlark.True) == nil,
		"active operands should permit a fresh symmetric difference, with numeric and NaN overlaps canceled")
	for _, s := range []*starlark.Set{left, right} {
		err := s.Insert(starlark.True)
		require(err != nil && err.Error() == "cannot insert into hash table during iteration", "operand guard lost: %v", err)
	}
	il.Done()
	ir.Done()
	require(left.Insert(starlark.None) == nil && right.Insert(starlark.None) == nil, "symmetric difference leaked an iterator")
	var value starlark.Value
	checkWord := func(it starlark.Iterator, word uint64) {
		require(it.Next(&value), "missing symmetric difference member")
		f, ok := value.(starlark.Float)
		require(ok && math.Float64bits(float64(f)) == word, "expected original float word %x, got %v", word, value)
	}
	checkInt := func(it starlark.Iterator) {
		require(it.Next(&value) && value.Type() == "int" && value.String() == "8", "integer survivor lost: %v", value)
	}
	forward, backward, all := result.Iterate(), reverse.Iterate(), full.Iterate()
	defer forward.Done()
	defer backward.Done()
	defer all.Done()
	checkWord(forward, seven)
	checkInt(forward)
	checkInt(backward)
	checkWord(backward, seven)
	checkWord(all, a)
	checkWord(all, negZero)
	checkWord(all, seven)
	checkInt(all)
	fmt.Println("active guards retained/retired correctly; numeric aliases cancel and survivors keep their exact order and words")
	wide, empty := starlark.NewSet(1025), new(starlark.Set)
	for i := range 1025 {
		require(wide.Insert(starlark.MakeInt(i)) == nil, "seed wide")
	}
	require(xor(wide, empty).Len() == 1025 && xor(empty, wide).Len() == 1025 && xor(wide, wide).Len() == 0,
		"uncapped Go host snapshots should succeed")
	fmt.Println("Go-only 1,025-member receiver/operand/self snapshots all succeed")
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
	frozen(globals)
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
	hostControls()
}
