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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-clear"}, path, read(path), nil)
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
	result, err := starlark.Call(&starlark.Thread{Name: "bound-clear"}, method, args, kwargs)
	require(result == nil && err != nil && err.Error() == want, "bound clear: result %v, error %v, want %q", result, err, want)
}

func clear(method starlark.Value) {
	result, err := starlark.Call(&starlark.Thread{Name: "bound-clear"}, method, nil, nil)
	require(err == nil && result == starlark.None, "bound clear: result %v, error %v", result, err)
}

func frozen(globals starlark.StringDict) {
	s, alias := globals["s"], globals["alias"]
	saved := globals["saved"].(*starlark.Builtin)
	require(alias == s && saved.Receiver() == s && globals["other"] != s, "receiver identity changed")
	only := globals["only_nonempty"].(*starlark.Builtin)
	guard := "clear: cannot clear frozen hash table"
	methodFault(saved, nil, nil, guard)
	methodFault(only, nil, nil, guard)
	key := starlark.MakeInt(1)
	for _, name := range []string{"only_virgin", "only_emptied"} {
		empty := globals[name].(*starlark.Builtin)
		clear(empty)
		clear(empty)
		methodFault(empty, starlark.Tuple{key}, nil, "clear: got 1 arguments, want 0")
		methodFault(empty, starlark.Tuple{key}, []starlark.Tuple{{starlark.String("key"), key}}, "clear: unexpected keyword arguments")
		require(empty.Receiver().String() == "set([])", "%s: frozen empty target changed", name)
	}
	require(s.String() == "set([99])" && only.Receiver().String() == "set([4])", "frozen nonempty target changed")
}

// Go host probes distinguish the bound empty shortcut from Set.Clear and
// exercise guard priority that cannot be reached from an empty source loop.
func activeHosts() {
	for _, nonempty := range []bool{false, true} {
		s := new(starlark.Set)
		if nonempty {
			require(s.Insert(starlark.MakeInt(7)) == nil, "seed insertion failed")
		}
		method, err := s.Attr("clear")
		require(err == nil && method != nil, "get clear: %v", err)
		it := s.Iterate()
		if nonempty {
			methodFault(method, nil, nil, "clear: cannot clear hash table during iteration")
			s.Freeze()
			methodFault(method, nil, nil, "clear: cannot clear frozen hash table")
		} else {
			clear(method)
			err = s.Clear()
			require(err != nil && err.Error() == "cannot clear hash table during iteration", "unbound empty host Clear: %v", err)
			s.Freeze()
			clear(method)
		}
		it.Done()
	}
}

// A Go host receiver can carry more (and different) keys than the checked
// runtime profile. The pinned method does not inspect them before clearing.
func widerHost() {
	s := starlark.NewSet(1025)
	for i := range 1024 {
		require(s.Insert(starlark.MakeInt(i)) == nil, "seed %d failed", i)
	}
	require(s.Insert(starlark.String("text")) == nil && s.Len() == 1025, "wide seed failed")
	method, err := s.Attr("clear")
	require(err == nil, "get clear: %v", err)
	clear(method)
	require(s.Len() == 0, "wider receiver was not emptied")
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
	fmt.Println("frozen nonempty refusal, empty/re-cleared success, and argument priority passed")
	paths, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(paths) > 0, "fault fixtures: %v", err)
	for _, path := range paths {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		diag, diagErr := os.ReadFile(stem + ".diag")
		kind := "shared fault"
		if os.IsNotExist(diagErr) {
			diag = read(stem + ".go-diag")
			kind = "Go virgin-table diagnostic differs from checked key refusal"
		} else {
			require(diagErr == nil, "%s: %v", stem, diagErr)
		}
		require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
		require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
		want := string(read(stem + ".set"))
		require(globals["s"] != nil && globals["s"].String() == want && globals["s"] == globals["alias"],
			"%s: wrong reached set/alias: %v", stem, globals["s"])
		effects(globals, stem+".events")
		fmt.Printf("%s: %s %q, effects %s\n", filepath.Base(stem), kind, diag, read(stem+".events"))
	}
	activeHosts()
	widerHost()
	fmt.Println("Go host active-empty shortcut, nonempty guard priority, and wider-table control passed")
}
