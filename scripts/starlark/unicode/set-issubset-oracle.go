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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-issubset"}, path, read(path), nil)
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
	method, err := s.Attr("issubset")
	require(err == nil && method != nil, "get issubset: %v", err)
	return method.(*starlark.Builtin)
}

func call(method *starlark.Builtin, arg *starlark.Set) bool {
	value, err := starlark.Call(&starlark.Thread{Name: "bound-issubset"}, method, starlark.Tuple{arg}, nil)
	flag, ok := value.(starlark.Bool)
	require(err == nil && ok, "expected Boolean issubset result, got %v, %v", value, err)
	return bool(flag)
}

func frozen(globals starlark.StringDict) {
	left, right := globals["left"].(*starlark.Set), globals["right"].(*starlark.Set)
	saved := globals["saved"].(*starlark.Builtin)
	hidden := globals["only_method"].(*starlark.Builtin)
	h := hidden.Receiver().(*starlark.Set)
	require(globals["alias"] == left && saved.Receiver() == left && left != right, "bound receiver identity changed")
	leftText, rightText := left.String(), right.String()
	require(call(saved, right) && call(saved, left) && !call(bind(right), left) && call(hidden, h), "wrong frozen input result")
	for _, s := range []*starlark.Set{left, right, h} {
		err := s.Insert(starlark.MakeInt(22))
		require(err != nil && err.Error() == "cannot insert into frozen hash table", "receiver was not frozen: %v", err)
	}
	require(left.String() == leftText && right.String() == rightText && h.String() == "set([21])", "operands changed")
	fmt.Println("frozen inputs (including a method-only receiver) compare without mutation")
}

func hostControls() {
	left, right := new(starlark.Set), new(starlark.Set)
	for _, item := range []struct {
		s      *starlark.Set
		values []starlark.Value
	}{
		{left, []starlark.Value{starlark.Float(math.Float64frombits(0x7ff8000000000042)), starlark.Float(math.Copysign(0, -1)), starlark.MakeInt(7), starlark.None}},
		{right, []starlark.Value{starlark.Float(math.Float64frombits(0x7ff8000000000001)), starlark.MakeInt(0), starlark.Float(7)}},
	} {
		for _, v := range item.values {
			require(item.s.Insert(v) == nil, "seed %v failed", v)
		}
	}
	il, ir := left.Iterate(), right.Iterate()
	require(!call(bind(left), right) && call(bind(right), left), "active inputs or distinct representations changed Boolean inclusion")
	// Wider operand: a hash fault must retire its temporary iterator too.
	bad := starlark.NewList([]starlark.Value{starlark.NewList(nil)})
	_, err := starlark.Call(&starlark.Thread{}, bind(left), starlark.Tuple{bad}, nil)
	require(err != nil && err.Error() == "issubset: unhashable type: list" && bad.Append(starlark.None) == nil,
		"hash fault or temporary iterator cleanup: %v", err)
	for _, s := range []*starlark.Set{left, right} {
		err := s.Insert(starlark.True)
		require(err != nil && err.Error() == "cannot insert into hash table during iteration", "operand guard lost: %v", err)
	}
	il.Done()
	ir.Done()
	require(left.Insert(starlark.True) == nil && right.Insert(starlark.True) == nil, "issubset leaked an iterator")
	for _, item := range []struct {
		s     *starlark.Set
		words []uint64
	}{
		{left, []uint64{0x7ff8000000000042, 0x8000000000000000}}, {right, []uint64{0x7ff8000000000001}},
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
	fmt.Println("host active guards preserved, temporary iterators retired on true, false and hash fault; original words unchanged")
	wide, empty := starlark.NewSet(1025), new(starlark.Set)
	for i := range 1025 {
		require(wide.Insert(starlark.MakeInt(i)) == nil, "could not seed wide set")
	}
	require(!call(bind(wide), empty) && call(bind(empty), wide) && call(bind(wide), wide), "Go wider-input control failed")
	fmt.Println("Go-only 1,025-member receiver/operand/self succeed as Boolean comparisons")
}

// Host-only iterator: track pulls separately from hashes. In the full-cover
// case the first unhashable list is pulled but not hashed, and the second
// is not pulled. This is not a new checked iterable feature.
type tracedOperand struct {
	*starlark.List
	pulls, retired int
}

type tracedIterator struct {
	starlark.Iterator
	owner *tracedOperand
}

func (x *tracedOperand) Iterate() starlark.Iterator {
	return &tracedIterator{x.List.Iterate(), x}
}

func (it *tracedIterator) Next(out *starlark.Value) bool {
	it.owner.pulls++
	return it.Iterator.Next(out)
}

func (it *tracedIterator) Done() {
	it.owner.retired++
	it.Iterator.Done()
}

func scanControls() {
	one := starlark.MakeInt(1)
	miss := starlark.MakeInt(88)
	bad := starlark.NewList(nil)
	virgin, drained, left := new(starlark.Set), new(starlark.Set), new(starlark.Set)
	require(drained.Insert(one) == nil && drained.Clear() == nil && left.Insert(one) == nil, "seed subset pull probes")
	for _, test := range []struct {
		receiver *starlark.Set
		method   string
		items    []starlark.Value
		pulls    int
		want     starlark.Bool
		diag     string
	}{
		{virgin, "issubset", []starlark.Value{bad}, 0, starlark.True, ""},
		{drained, "issubset", []starlark.Value{bad}, 1, starlark.True, ""},
		{left, "issubset", []starlark.Value{miss, starlark.Float(1), bad, bad}, 3, starlark.True, ""},
		{left, "issubset", []starlark.Value{miss}, 2, starlark.False, ""},
		{left, "issubset", []starlark.Value{miss, bad}, 2, starlark.False, "issubset: unhashable type: list"},
		{left, "issuperset", []starlark.Value{miss, bad}, 1, starlark.False, ""},
	} {
		input := &tracedOperand{List: starlark.NewList(test.items)}
		method, err := test.receiver.Attr(test.method)
		require(err == nil && method != nil, "%s lookup: %v", test.method, err)
		result, err := starlark.Call(&starlark.Thread{}, method, starlark.Tuple{input}, nil)
		if test.diag == "" {
			require(err == nil && result == test.want, "%s(%v): %v, %v", test.method, test.items, result, err)
		} else {
			require(err != nil && err.Error() == test.diag, "%s(%v): %v", test.method, test.items, err)
		}
		require(input.pulls == test.pulls && input.retired == 1 && input.Append(starlark.None) == nil,
			"%s(%v): pulls=%d, retired=%d", test.method, test.items, input.pulls, input.retired)
		fmt.Printf("host %s %v on %v: %d Next calls, iterator retired\n", test.method, test.items, test.receiver, input.pulls)
	}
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
	scanControls()
}
