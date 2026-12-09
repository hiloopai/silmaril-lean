// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
	"bytes"
	"fmt"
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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-add"}, path, read(path), nil)
}

func compare(value starlark.Value, path string) {
	got, ok := starlark.AsString(value)
	require(ok && bytes.Equal([]byte(got), read(path)), "%s: got %q (%v)", path, got, value)
	fmt.Printf("%s: %q matches\n", filepath.Base(path), got)
}

func effects(globals starlark.StringDict, path string) {
	got := globals["events"]
	want := string(read(path))
	require(got != nil && got.String() == want, "%s effects: got %v, want %s", path, got, want)
}

func methodFault(method starlark.Value, args, kwargs starlark.Tuple, want string) {
	var pairs []starlark.Tuple
	if kwargs != nil {
		pairs = []starlark.Tuple{kwargs}
	}
	result, err := starlark.Call(&starlark.Thread{Name: "bound-add"}, method, args, pairs)
	require(result == nil && err != nil && err.Error() == want, "bound add: result %v, error %v, want %q", result, err, want)
}

func frozen(globals starlark.StringDict) {
	s, alias := globals["s"], globals["alias"]
	saved, only := globals["saved"].(*starlark.Builtin), globals["only_method"].(*starlark.Builtin)
	require(alias == s && saved.Receiver() == s && globals["other"] != s, "receiver identity changed")
	before := s.String()
	key := starlark.MakeInt(1)
	methodFault(saved, starlark.Tuple{key}, nil, "add: cannot insert into frozen hash table")
	methodFault(saved, starlark.Tuple{starlark.NewList(nil)}, nil, "add: cannot insert into frozen hash table")
	methodFault(saved, nil, nil, "add: got 0 arguments, want 1")
	methodFault(saved, nil, starlark.Tuple{starlark.String("key"), key}, "add: unexpected keyword arguments")
	methodFault(only, starlark.Tuple{key}, nil, "add: cannot insert into frozen hash table")
	require(s.String() == before && only.Receiver().String() == "set([4])", "frozen method changed storage")
}

// Go-only host control: freeze an already active receiver, not source freeze.
func freezeDuringIteration() {
	s := starlark.NewSet(0)
	key := starlark.MakeInt(3)
	require(s.Insert(key) == nil, "seed failed")
	method, err := s.Attr("add")
	require(err == nil, "get add: %v", err)
	it := s.Iterate()
	defer it.Done()
	args := starlark.Tuple{key}
	methodFault(method, args, nil, "add: cannot insert into hash table during iteration")
	s.Freeze()
	methodFault(method, starlark.Tuple{starlark.NewList(nil)}, nil, "add: cannot insert into frozen hash table")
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
	fmt.Println("frozen bound methods, receiver-only freezing, and argument priority passed")
	paths, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(paths) > 0, "fault fixtures: %v", err)
	for _, path := range paths {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		diag, diagErr := os.ReadFile(stem + ".diag")
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
			require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
			want := "set([3, 1.0, -0.0])"
			if filepath.Base(stem) == "arg_fault" {
				want = "set([3, 1.0, -0.0, 7])"
			}
			require(globals["s"] != nil && globals["s"].String() == want && globals["s"] == globals["alias"],
				"%s: wrong reached set/alias: %v", stem, globals["s"])
			fmt.Printf("%s: shared fault %q, effects %s\n", filepath.Base(stem), diag, read(stem+".events"))
		} else {
			require(os.IsNotExist(diagErr) && err == nil && globals["out"] == starlark.None && globals["after"] != nil,
				"%s: %v / %v", stem, diagErr, err)
			fmt.Printf("%s: checked-only refusal; Go accepts the same source\n", filepath.Base(stem))
			compare(globals["result"], stem+".bytes")
		}
		effects(globals, stem+".events")
	}
	freezeDuringIteration()
	fmt.Println("Go-only freeze-during-iteration control passed")
}
