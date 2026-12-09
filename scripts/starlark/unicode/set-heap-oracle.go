// Run from the pinned Starlark-Go module, using Go 1.25.14.
package main

import (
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

func read(path string) string {
	b, err := os.ReadFile(path)
	require(err == nil, "%s: %v", path, err)
	return string(b)
}

func memberBytes(v starlark.Value) string {
	list, ok := v.(*starlark.List)
	require(ok, "not a list: %v", v)
	var parts []string
	for i := 0; i < list.Len(); i++ {
		s, ok := starlark.AsString(list.Index(i))
		require(ok, "not text: %v", list.Index(i))
		parts = append(parts, s)
	}
	return strings.Join(parts, "\n")
}

func main() {
	require(runtime.Version() == "go1.25.14" && len(os.Args) == 3,
		"expected Go 1.25.14, a fixture directory, and the Starlark source path")
	dir, source := os.Args[1], read(os.Args[2])
	thread := &starlark.Thread{Name: "set-heap"}
	zero := &syntax.FileOptions{}
	_, disabled := starlark.ExecFileOptions(zero, thread, "set-heap.star", source, nil)
	require(disabled != nil && strings.Contains(disabled.Error(), "does not support sets"), "zero options: %v", disabled)
	shadow, err := starlark.ExecFileOptions(zero, thread, "shadow.star", "def set(x):\n    return x\nout = set(17)\n", nil)
	require(err == nil && shadow["out"] == starlark.MakeInt(17), "local set binding: %v", err)
	gs, err := starlark.ExecFileOptions(&syntax.FileOptions{Set: true}, thread, "set-heap.star", source, nil)
	require(err == nil, "%v", err)
	fmt.Println("explicit Go opt-in; zero options reject the universal but allow a lexical set binding")
	for _, name := range []string{"empty", "list_result", "tuple_result", "grown"} {
		got := memberBytes(gs[name])
		require(got == read(filepath.Join(dir, name+".members")), "%s: member order/bytes differ", name)
		fmt.Printf("%s: member bytes match (%q)\n", name, got)
	}
	require(gs["events"].String() == "[1]", "constructor operand effects: %v", gs["events"])
	s := gs["s"].(*starlark.Set)
	holder := gs["holder"].(*starlark.List)
	require(holder.Index(0) == s && holder.Index(1) == s && holder.Index(2) != s && s.Type() == "set", "set identity or type")
	it := s.Iterate()
	err = s.Insert(starlark.NewList(nil))
	it.Done()
	require(err != nil && err.Error() == "cannot insert into frozen hash table", "frozen set fault: %v", err)
	live := starlark.NewSet(0)
	liveIter := live.Iterate()
	err = live.Insert(starlark.NewList(nil))
	require(err != nil && err.Error() == "cannot insert into hash table during iteration", "live guard: %v", err)
	live.Freeze()
	err = live.Insert(starlark.NewList(nil))
	liveIter.Done()
	require(err != nil && err.Error() == "cannot insert into frozen hash table", "frozen beats active: %v", err)
	fmt.Println("allocation identity, published alias freeze, and pre-hash guard order match the runtime checks")

	for _, item := range [][3]string{
		{"bad_member", "set: unhashable type: list", "[1]"},
		{"wrong_operand", "set: for parameter 1: got int, want iterable", "[1]"},
		{"keywords_before_arity", "set: unexpected keyword arguments", "[1, 2, 3]"},
		{"arity_before_projection", "set: got 2 arguments, want at most 1", "[1, 2]"},
		{"active_alias", "add: cannot insert into hash table during iteration", "[1]"},
		{"late_bad_member", "set: unhashable type: dict", "[1]"},
	} {
		events := starlark.NewList(nil)
		_, err := starlark.Call(thread, gs[item[0]], starlark.Tuple{events}, nil)
		require(err != nil && err.Error() == item[1] && events.String() == item[2],
			"%s: %v, effects=%v", item[0], err, events)
		fmt.Printf("Go %s: %v; reached %s\n", item[0], err, events)
	}
	for _, item := range [][2]string{{"at_limit", "0"}, {"over_limit", "0"}, {"text_key", `"go accepts this"`}} {
		out, err := starlark.Call(thread, gs[item[0]], nil, nil)
		require(err == nil && memberBytes(out) == item[1], "%s: %v", item[0], err)
		fmt.Printf("Go %s: succeeds with member bytes %q\n", item[0], item[1])
	}
}
