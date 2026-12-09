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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-update"}, path, read(path), nil)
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
	method, err := s.Attr("update")
	require(err == nil && method != nil, "get update: %v", err)
	return method.(*starlark.Builtin)
}

func call(method *starlark.Builtin, args starlark.Tuple, diagnostic string) {
	value, err := starlark.Call(&starlark.Thread{Name: "bound-update"}, method, args, nil)
	if diagnostic == "" {
		require(err == nil && value == starlark.None, "expected None, got %v, %v", value, err)
	} else {
		require(value == nil && err != nil && err.Error() == diagnostic, "expected %q, got %v, %v", diagnostic, value, err)
	}
}

func frozen(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	saved := globals["saved"].(*starlark.Builtin)
	hidden := globals["only_method"].(*starlark.Builtin)
	empty := globals["empty"].(*starlark.Set)
	h := hidden.Receiver().(*starlark.Set)
	require(globals["alias"] == left && saved.Receiver() == left && left != right, "bound receiver identity changed")
	leftText, rightText := left.String(), right.String()
	call(saved, nil, "")
	call(saved, starlark.Tuple{empty}, "")
	call(bind(empty), starlark.Tuple{empty}, "")
	call(saved, starlark.Tuple{right}, "update: cannot insert into frozen hash table")
	call(hidden, starlark.Tuple{h}, "update: cannot insert into frozen hash table")
	require(left.String() == leftText && right.String() == rightText && h.String() == "set([21])", "frozen operands changed")
	fmt.Println("frozen zero/empty succeed; nonempty duplicates and method-only self fault")
}

func seed(values ...starlark.Value) *starlark.Set {
	s := new(starlark.Set)
	for _, value := range values {
		require(s.Insert(value) == nil, "seed %v", value)
	}
	return s
}

func hostControls() {
	a := starlark.Float(math.Float64frombits(0x7ff8000000000042))
	b := starlark.Float(math.Float64frombits(0x7ff8000000000001))
	left, right := seed(a, starlark.Float(math.Copysign(0, -1))), seed(b, starlark.MakeInt(0), starlark.Float(7))
	method := bind(left)
	call(method, starlark.Tuple{left}, "update: cannot insert into hash table during iteration")
	// A subsequent insertion proves the self iterator was cleaned after the fault.
	require(left.Insert(a) == nil, "self-update leaked a guard")
	ir := right.Iterate()
	call(method, starlark.Tuple{right}, "")
	require(right.Insert(starlark.True) != nil, "update removed an existing operand guard")
	ir.Done()
	require(right.Insert(b) == nil, "update leaked an operand guard")
	il := left.Iterate()
	call(method, nil, "")
	call(method, starlark.Tuple{seed()}, "")
	call(method, starlark.Tuple{right}, "update: cannot insert into hash table during iteration")
	require(left.Insert(starlark.True) != nil, "update removed an existing receiver guard")
	il.Done()
	call(method, starlark.Tuple{right}, "")
	require(left.Len() == 3 && right.Len() == 3, "duplicate path grew or edited operand")
	for _, item := range []struct {
		s     *starlark.Set
		words []uint64
	}{
		{left, []uint64{0x7ff8000000000042, 0x8000000000000000, 0x401c000000000000}}, {right, []uint64{0x7ff8000000000001}},
	} {
		iter := item.s.Iterate()
		for _, word := range item.words {
			var v starlark.Value
			require(iter.Next(&v), "missing original member")
			f, ok := v.(starlark.Float)
			require(ok && math.Float64bits(float64(f)) == word, "expected original word %x, got %v", word, v)
		}
		iter.Done()
	}
	// Frozen priority while a previously live guard still exists.
	il = left.Iterate()
	left.Freeze()
	call(method, starlark.Tuple{right}, "update: cannot insert into frozen hash table")
	call(method, starlark.Tuple{left}, "update: cannot insert into frozen hash table")
	il.Done()
	bad := starlark.NewList([]starlark.Value{starlark.MakeInt(2), starlark.NewList(nil)})
	partial := seed(starlark.MakeInt(1))
	call(bind(partial), starlark.Tuple{bad}, "update: unhashable type: list")
	require(partial.String() == "set([1, 2])" && bad.Append(starlark.None) == nil, "wider fault rollback or leaked iterator")
	fmt.Println("host guards and exact original words preserved; wider hash fault kept prior insert and retired iterator")
	wide, empty := starlark.NewSet(1025), seed()
	for i := range 1025 {
		require(wide.Insert(starlark.MakeInt(i)) == nil, "seed wide set")
	}
	call(bind(wide), starlark.Tuple{seed(starlark.MakeInt(0))}, "")
	call(bind(empty), starlark.Tuple{wide}, "")
	require(empty.Len() == 1025 && wide.Len() == 1025, "uncapped Go host cases changed")
	fmt.Println("Go-only host 1,025-member receiver and operand succeed")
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
		if wider, e := os.ReadFile(stem + ".go-set"); e == nil {
			want = string(wider)
		} else {
			require(os.IsNotExist(e), "%s: %v", stem, e)
		}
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
			kind = "Go wider-call fault; checked refused before any update writes"
		} else {
			require(e == nil, "%s: %v", stem, e)
		}
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		fmt.Printf("%s: %s %q, effects %s, reached %s\n", filepath.Base(stem), kind, diag, read(stem+".events"), want)
	}
	hostControls()
}
