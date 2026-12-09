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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-symmetric-difference"}, path, read(path), nil)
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
	method, err := s.Attr("symmetric_difference")
	require(err == nil && method != nil, "get symmetric_difference: %v", err)
	return method.(*starlark.Builtin)
}

func call(method *starlark.Builtin, arg *starlark.Set) *starlark.Set {
	value, err := starlark.Call(&starlark.Thread{Name: "bound-symmetric-difference"}, method, starlark.Tuple{arg}, nil)
	set, ok := value.(*starlark.Set)
	require(err == nil && ok && set != method.Receiver() && set != arg, "expected fresh symmetric_difference result, got %v, %v", value, err)
	return set
}

func frozen(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	saved := globals["saved"].(*starlark.Builtin)
	require(globals["alias"] == left && saved.Receiver() == left && left != right, "bound receiver identity changed")
	seen := map[*starlark.Set]bool{left: true, right: true}
	for _, name := range []string{"merged", "self", "empty_left", "copy"} {
		s := globals[name].(*starlark.Set)
		require(!seen[s], "%s was not fresh", name)
		seen[s] = true
	}
	leftText, rightText := left.String(), right.String()
	for _, item := range []struct {
		arg  *starlark.Set
		want string
	}{
		{left, "set([])"}, {right, "set([None, 11.5, 10, 99, False, 21.5])"},
	} {
		result := call(saved, item.arg)
		require(result.String() == item.want, "frozen operands: got %v, want %s", result, item.want)
		require(result.Insert(starlark.MakeInt(55)) == nil, "result was not mutable")
	}
	hidden := globals["only_method"].(*starlark.Builtin)
	h := hidden.Receiver().(*starlark.Set)
	require(h.Insert(starlark.MakeInt(22)) != nil, "method-only receiver was not frozen")
	result := call(hidden, h)
	require(result.Insert(starlark.MakeInt(22)) == nil && result.String() == "set([22])", "self difference result was not mutable")
	require(left.String() == leftText && right.String() == rightText && h.String() == "set([21])", "operands changed")
	fmt.Println("frozen (including self and method-only) operands stay unchanged; all results are fresh and mutable")
}

func hostControls() {
	left, right := new(starlark.Set), new(starlark.Set)
	require(left.Insert(starlark.Float(math.Float64frombits(0x7ff8000000000042))) == nil, "seed left NaN failed")
	require(left.Insert(starlark.MakeInt(7)) == nil, "seed int failed")
	require(right.Insert(starlark.Float(math.Copysign(0, -1))) == nil, "seed zero failed")
	require(right.Insert(starlark.Float(7)) == nil, "seed float failed")
	il, ir := left.Iterate(), right.Iterate()
	result := call(bind(left), right)
	require(result.Len() == 2 && result.Insert(starlark.True) == nil, "active operands should permit fresh symmetric_difference")
	for _, s := range []*starlark.Set{left, right} {
		err := s.Insert(starlark.True)
		require(err != nil && err.Error() == "cannot insert into hash table during iteration", "operand guard lost: %v", err)
	}
	il.Done()
	ir.Done()
	require(left.Insert(starlark.None) == nil && right.Insert(starlark.None) == nil, "symmetric_difference leaked an iterator")
	it := result.Iterate()
	defer it.Done()
	for _, word := range []uint64{0x7ff8000000000042, 0x8000000000000000} {
		var value starlark.Value
		require(it.Next(&value), "missing difference member")
		f, ok := value.(starlark.Float)
		require(ok && math.Float64bits(float64(f)) == word, "expected original float word %x, got %v", word, value)
	}
	fmt.Println("host active guards retained/retired correctly; left-only NaN and right-only signed-zero words retained exactly")
	wide, empty := starlark.NewSet(1025), new(starlark.Set)
	for i := range 1025 {
		require(wide.Insert(starlark.MakeInt(i)) == nil, "could not seed wide set")
	}
	require(call(bind(wide), empty).Len() == 1025 && call(bind(empty), wide).Len() == 1025 && call(bind(wide), wide).Len() == 0,
		"Go wider-input control failed")
	fmt.Println("Go-only wide snapshots succeed even above the checked input and result caps")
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
		require(globals["right"] != nil && globals["right"].String() == "set([99, 7.0, 0, True, 1, False, 21.5])",
			"%s: right operand changed: %v", stem, globals["right"])
		effects(globals, stem+".events")
		if _, e := os.Stat(stem + ".go-out"); e == nil {
			require(err == nil && globals["after"] != nil && globals["after"].String() == "99", "%s: Go wider result: %v", stem, err)
			fmt.Printf("%s: wider Go-only success; checked profile refuses; ", filepath.Base(stem))
			compare(globals["out"], stem+".go-out")
			continue
		}
		kind := "shared fault"
		diag, e := os.ReadFile(stem + ".diag")
		if os.IsNotExist(e) {
			diag = read(stem + ".go-diag")
			kind = "Go wider-iterable fault; checked rejects shape first"
		} else {
			require(e == nil, "%s: %v", stem, e)
		}
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		fmt.Printf("%s: %s %q, effects %s\n", filepath.Base(stem), kind, diag, read(stem+".events"))
	}
	hostControls()
}
