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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-iteration"}, path, read(path), nil)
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

// Go-only retirement probe: Init does not freeze globals as ExecFileOptions
// does. A duplicate insertion checks mutability without changing the order.
func retirement(path string, opts *syntax.FileOptions, wantErr string, names ...string) {
	_, program, err := starlark.SourceProgramOptions(opts, path, read(path), func(string) bool { return false })
	require(err == nil, "%s: %v", path, err)
	globals, err := program.Init(&starlark.Thread{Name: "go-retirement-only"}, nil)
	require((wantErr == "" && err == nil) || (err != nil && err.Error() == wantErr), "%s: %v", path, err)
	for _, name := range names {
		s, ok := globals[name].(*starlark.Set)
		require(ok, "%s: no set %s", path, name)
		before := s.String()
		err = s.Insert(starlark.MakeInt(2))
		require(err == nil && s.String() == before, "%s: iterator remained active or order changed: %v", path, err)
	}
}

func nestedGuard() {
	s := starlark.NewSet(0)
	alias := s
	x := starlark.MakeInt(2)
	require(s.Insert(x) == nil, "seed insertion failed")
	outer, inner := s.Iterate(), alias.Iterate()
	var a, b starlark.Value
	require(outer.Next(&a) && inner.Next(&b) && a.String() == "2" && b.String() == "2",
		"nested alias cursors do not start independently")
	for _, it := range []starlark.Iterator{inner, outer} {
		err := alias.Insert(x)
		require(err != nil && err.Error() == "cannot insert into hash table during iteration", "active guard: %v", err)
		it.Done()
	}
	require(alias.Insert(x) == nil, "retiring both cursors did not release mutable set")
	active := s.Iterate()
	s.Freeze()
	err := alias.Insert(x)
	require(err != nil && err.Error() == "cannot insert into frozen hash table", "frozen guard: %v", err)
	active.Done()
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 2,
		"expected Go 1.25.14 and a fixture directory")
	dir := os.Args[1]
	zero, enabled := &syntax.FileOptions{}, &syntax.FileOptions{Set: true}
	path := filepath.Join(dir, "success.star")
	_, err := run(path, zero)
	require(err != nil && strings.Contains(err.Error(), "does not support sets"), "zero opts: %v", err)
	for _, opts := range []*syntax.FileOptions{zero, enabled} {
		globals, err := run(filepath.Join(dir, "shadow.star"), opts)
		require(err == nil, "lexical set, opts Set=%t: %v", opts.Set, err)
		compare(globals["out"], filepath.Join(dir, "shadow.bytes"))
	}
	fmt.Println("zero-options rejection and both lexical-shadowing controls passed")
	globals, err := run(path, enabled)
	require(err == nil, "%v", err)
	effects(globals, filepath.Join(dir, "success.events"))
	for _, name := range strings.Fields(string(read(filepath.Join(dir, "globals.txt")))) {
		compare(globals[name], filepath.Join(dir, name+".bytes"))
	}
	text, err := starlark.Call(&starlark.Thread{Name: "frozen-set"}, globals["walk"], starlark.Tuple{globals["s"]}, nil)
	require(err == nil, "frozen iteration: %v", err)
	compare(text, filepath.Join(dir, "frozen.bytes"))
	retirement(path, enabled, "", "s", "numbers")
	faults, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(faults) == 5, "fault fixtures: %v", err)
	for _, path := range faults {
		stem := strings.TrimSuffix(path, ".star")
		globals, err := run(path, enabled)
		diag, diagErr := os.ReadFile(stem + ".diag")
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", stem, err, diag)
			require(globals["out"] == nil && globals["after"] == nil, "%s: assignment or next statement ran", stem)
			retirement(path, enabled, string(diag), "s")
			fmt.Printf("%s: shared fault %q, reached %s\n", filepath.Base(stem), diag, read(stem+".events"))
		} else {
			require(os.IsNotExist(diagErr) && err == nil && globals["after"] != nil, "%s: %v / %v", stem, diagErr, err)
			fmt.Println("checked-only extension cutoff: Go accepts the same source")
			compare(globals["out"], stem+".bytes")
		}
		effects(globals, stem+".events")
	}
	nestedGuard()
	fmt.Println("Go-only active/frozen guard and unsealed iterator retirement probes passed")
}
