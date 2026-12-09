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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-discard"}, path, read(path), nil)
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

func methodFault(method starlark.Value, args starlark.Tuple, kwargs []starlark.Tuple, want string) {
	result, err := starlark.Call(&starlark.Thread{Name: "bound-discard"}, method, args, kwargs)
	require(result == nil && err != nil && err.Error() == want, "bound discard: result %v, error %v, want %q", result, err, want)
}

func frozen(globals starlark.StringDict) {
	s, alias := globals["s"], globals["alias"]
	saved, only := globals["saved"].(*starlark.Builtin), globals["only_method"].(*starlark.Builtin)
	require(alias == s && saved.Receiver() == s && globals["other"] != s, "receiver identity changed")
	before := s.String()
	key := starlark.MakeInt(1)
	guard := "discard: cannot delete from frozen hash table"
	methodFault(saved, starlark.Tuple{key}, nil, guard)
	methodFault(saved, starlark.Tuple{starlark.MakeInt(99)}, nil, guard)
	methodFault(saved, starlark.Tuple{starlark.NewList(nil)}, nil, guard)
	methodFault(saved, nil, nil, "discard: got 0 arguments, want 1")
	methodFault(saved, nil, []starlark.Tuple{{starlark.String("key"), key}}, "discard: unexpected keyword arguments")
	methodFault(only, starlark.Tuple{key}, nil, guard)
	require(s.String() == before && only.Receiver().String() == "set([4])", "frozen method changed storage")
}

// Go-only host probe; freeze while an iterator is already open.
func freezeDuringIteration() {
	s := starlark.NewSet(0)
	method, err := s.Attr("discard")
	require(err == nil && method != nil, "get discard: %v", err)
	it := s.Iterate()
	defer it.Done()
	args := starlark.Tuple{starlark.MakeInt(3)}
	methodFault(method, args, nil, "discard: cannot delete from hash table during iteration")
	s.Freeze()
	methodFault(method, starlark.Tuple{starlark.NewList(nil)}, nil, "discard: cannot delete from frozen hash table")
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
	fmt.Println("frozen hit, miss, key and argument priority, and method-only freezing passed")
	paths, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(paths) > 0, "fault fixtures: %v", err)
	for _, path := range paths {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		diag, diagErr := os.ReadFile(stem + ".diag")
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
			require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
			first := "3, "
			if filepath.Base(stem) == "arg_fault" {
				first = ""
			}
			want := "set([" + first + "1.0, -0.0, True, 8, 9, 10, 11, 12])"
			require(globals["s"] != nil && globals["s"].String() == want && globals["s"] == globals["alias"],
				"%s: wrong reached set/alias: %v", stem, globals["s"])
			fmt.Printf("%s: shared fault %q, effects %s\n", filepath.Base(stem), diag, read(stem+".events"))
		} else {
			require(os.IsNotExist(diagErr) && err == nil && globals["out"] == starlark.None && globals["after"] != nil,
				"%s: %v / %v", stem, diagErr, err)
			fmt.Printf("%s: checked-only refusal; Go accepts the same absent key\n", filepath.Base(stem))
			compare(globals["result"], stem+".bytes")
		}
		effects(globals, stem+".events")
	}
	freezeDuringIteration()
	fmt.Println("Go-only freeze-during-iteration control passed")
}
