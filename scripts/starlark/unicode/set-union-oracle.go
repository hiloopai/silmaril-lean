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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-union"}, path, read(path), nil)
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

func bind(s *starlark.Set) *starlark.Builtin {
	method, err := s.Attr("union")
	require(err == nil && method != nil, "get union: %v", err)
	return method.(*starlark.Builtin)
}

func call(method *starlark.Builtin, args ...starlark.Value) *starlark.Set {
	value, err := starlark.Call(&starlark.Thread{Name: "bound-union"}, method, args, nil)
	set, ok := value.(*starlark.Set)
	require(err == nil && ok && set != method.Receiver(), "expected fresh union result, got %v, %v", value, err)
	return set
}

func frozen(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	saved := globals["saved"].(*starlark.Builtin)
	require(globals["alias"] == left && saved.Receiver() == left && left != right, "bound receiver identity changed")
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
		{left, leftText},
		{right, "set([1.0, -0.0, None, True, 7, 6, False, 9, 8, 10])"},
	} {
		result := call(saved, item.arg)
		require(result != item.arg && result.String() == item.want, "frozen operands: got %v, want %s", result, item.want)
		require(result.Insert(starlark.MakeInt(55)) == nil, "result was not mutable")
	}
	hidden := globals["only_method"].(*starlark.Builtin)
	require(hidden.Receiver().(*starlark.Set).Insert(starlark.MakeInt(22)) != nil, "method-only receiver was not frozen")
	result := call(hidden)
	require(result.Insert(starlark.MakeInt(22)) == nil && result.String() == "set([21, 22])", "zero-copy result was not mutable")
	require(left.String() == leftText && right.String() == rightText && hidden.Receiver().String() == "set([21])", "operands changed")
	fmt.Println("frozen (including self and method-only) operands stay unchanged; all results are fresh and mutable")
}

func hostControls() {
	left, right := new(starlark.Set), new(starlark.Set)
	for i, word := range []uint64{0x7ff8000000000042, 0x7ff8000000000084} {
		s := []*starlark.Set{left, right}[i]
		require(s.Insert(starlark.Float(math.Float64frombits(word))) == nil, "seed NaN failed")
	}
	require(left.Insert(starlark.Float(math.Copysign(0, -1))) == nil && right.Insert(starlark.MakeInt(0)) == nil, "seed zero failed")
	il, ir := left.Iterate(), right.Iterate()
	result := call(bind(left), right)
	require(result.Len() == 2 && result.Insert(starlark.True) == nil, "active operands should permit fresh union")
	for _, s := range []*starlark.Set{left, right} {
		err := s.Insert(starlark.True)
		require(err != nil && err.Error() == "cannot insert into hash table during iteration", "operand guard lost: %v", err)
	}
	il.Done()
	ir.Done()
	require(left.Insert(starlark.None) == nil && right.Insert(starlark.None) == nil, "union leaked an iterator")
	it := result.Iterate()
	defer it.Done()
	for _, word := range []uint64{0x7ff8000000000042, 0x8000000000000000} {
		var value starlark.Value
		require(it.Next(&value), "missing union member")
		f, ok := value.(starlark.Float)
		require(ok && math.Float64bits(float64(f)) == word, "expected original float word %x, got %v", word, value)
	}
	fmt.Println("host active guards retained/retired correctly; NaN and signed-zero words retained exactly")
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
		require(globals["right"] != nil && globals["right"].String() == "set([1, 0, False, True, 9, 8])",
			"%s: right operand changed: %v", stem, globals["right"])
		effects(globals, stem+".events")
		if _, e := os.Stat(stem + ".go-out"); e == nil {
			require(err == nil && globals["after"].String() == "99", "%s: wider Go-only result: %v", stem, err)
			fmt.Printf("%s: wider Go-only success; checked profile refuses; ", filepath.Base(stem))
			compare(globals["out"], stem+".go-out")
			continue
		}
		kind := "shared fault"
		diag, e := os.ReadFile(stem + ".diag")
		if os.IsNotExist(e) {
			diag = read(stem + ".go-diag")
			kind = "Go variadic diagnostic differs from checked arity refusal"
		} else {
			require(e == nil, "%s: %v", stem, e)
		}
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		fmt.Printf("%s: %s %q, effects %s\n", filepath.Base(stem), kind, diag, read(stem+".events"))
	}
	hostControls()
}
