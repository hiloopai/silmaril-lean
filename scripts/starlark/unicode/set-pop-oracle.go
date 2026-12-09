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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-pop"}, path, read(path), nil)
}

func effects(globals starlark.StringDict, path string) {
	got := globals["events"]
	want := string(read(path))
	require(got != nil && got.String() == want, "%s effects: got %v, want %s", path, got, want)
}

func methodFault(method starlark.Value, args starlark.Tuple, kwargs []starlark.Tuple, want string) {
	result, err := starlark.Call(&starlark.Thread{Name: "bound-pop"}, method, args, kwargs)
	require(result == nil && err != nil && err.Error() == want, "bound pop: result %v, error %v, want %q", result, err, want)
}

func popMethod(s *starlark.Set) starlark.Value {
	method, err := s.Attr("pop")
	require(err == nil && method != nil, "get pop: %v", err)
	return method
}

func pop(method starlark.Value) starlark.Value {
	value, err := starlark.Call(&starlark.Thread{Name: "bound-pop"}, method, nil, nil)
	require(err == nil && value != nil, "bound pop: %v", err)
	return value
}

const (
	emptyError  = "pop: empty set"
	frozenError = "pop: cannot delete from frozen hash table"
	activeError = "pop: cannot delete from hash table during iteration"
)

func frozen(globals starlark.StringDict) {
	s, alias := globals["s"], globals["alias"]
	saved := globals["saved"].(*starlark.Builtin)
	require(alias == s && saved.Receiver() == s && globals["other"] != s, "receiver identity changed")
	only := globals["only_nonempty"].(*starlark.Builtin)
	methodFault(saved, nil, nil, frozenError)
	methodFault(only, nil, nil, frozenError)
	key := starlark.MakeInt(1)
	for _, name := range []string{"only_virgin", "only_emptied"} {
		empty := globals[name].(*starlark.Builtin)
		methodFault(empty, nil, nil, emptyError)
		methodFault(empty, starlark.Tuple{key}, nil, "pop: got 1 arguments, want 0")
		methodFault(empty, starlark.Tuple{key}, []starlark.Tuple{{starlark.String("key"), key}}, "pop: unexpected keyword arguments")
		require(empty.Receiver().String() == "set([])", "%s: frozen empty target changed", name)
	}
	require(s.String() == "set([9, 10, 11, 12, 1, -0.0])" && only.Receiver().String() == "set([4])", "frozen nonempty target changed")
}

func hostControls() {
	for _, nonempty := range []bool{false, true} {
		s := new(starlark.Set)
		want := emptyError
		if nonempty {
			require(s.Insert(starlark.MakeInt(7)) == nil, "seed insertion failed")
			want = activeError
		}
		method := popMethod(s)
		it := s.Iterate()
		methodFault(method, nil, nil, want)
		s.Freeze()
		if nonempty {
			want = frozenError
		}
		methodFault(method, nil, nil, want)
		it.Done()
	}
	// Compare actual Float words, not just rendered NaN/zero strings. Equal
	// aliases inserted later do not replace either first representative.
	s := new(starlark.Set)
	for _, k := range []starlark.Value{starlark.Float(math.Float64frombits(0x7ff8000000000042)),
		starlark.Float(math.Float64frombits(0x7ff8000000000084)), starlark.Float(math.Copysign(0, -1)), starlark.MakeInt(0)} {
		require(s.Insert(k) == nil, "seed %v failed", k)
	}
	method := popMethod(s)
	for _, word := range []uint64{0x7ff8000000000042, 0x8000000000000000} {
		value, ok := pop(method).(starlark.Float)
		require(ok && math.Float64bits(float64(value)) == word, "pop did not return original word 0x%x: %v", word, value)
	}
	methodFault(method, nil, nil, emptyError)
	// These host cases are outside the checked profile, not shared results.
	wider := starlark.NewSet(1025)
	for i := range 1024 {
		require(wider.Insert(starlark.MakeInt(i)) == nil, "seed %d failed", i)
	}
	require(wider.Insert(starlark.String("text")) == nil && wider.Len() == 1025, "wide seed failed")
	require(pop(popMethod(wider)).String() == "0" && wider.Len() == 1024, "wider host pop failed")
	tupleSet := new(starlark.Set)
	require(tupleSet.Insert(starlark.Tuple{starlark.MakeInt(2)}) == nil, "tuple insertion failed")
	require(pop(popMethod(tupleSet)).String() == "(2,)" && tupleSet.Len() == 0, "tuple host pop failed")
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
		got, ok := starlark.AsString(globals[name])
		require(ok && bytes.Equal([]byte(got), read(filepath.Join(dir, name+".bytes"))), "%s: got %q", name, got)
		fmt.Printf("%s: %q matches\n", name, got)
	}
	frozen(globals)
	fmt.Println("frozen nonempty refusal, frozen virgin/drained empty priority and argument checks passed")
	paths, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(paths) > 0, "fault fixtures: %v", err)
	for _, path := range paths {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		diag := read(stem + ".diag")
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		want := string(read(stem + ".set"))
		require(globals["s"] != nil && globals["s"].String() == want && globals["s"] == globals["alias"],
			"%s: wrong reached set/alias: %v", stem, globals["s"])
		effects(globals, stem+".events")
		fmt.Printf("%s: shared fault %q, effects %s\n", filepath.Base(stem), diag, read(stem+".events"))
	}
	hostControls()
	fmt.Println("Go active/frozen priority, original NaN/signed-zero words, and Go-only wide/tuple controls passed")
}
