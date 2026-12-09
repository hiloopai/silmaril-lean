// Run against the pinned Go module; paths refer to unchanged Lean fixture sources.
package main

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

var options = syntax.FileOptions{Set: true}

func require(cond bool, format string, args ...any) {
	if !cond {
		panic(fmt.Sprintf(format, args...))
	}
}

func main() {
	require(len(os.Args) == 2, "usage: set-index-ior-oracle <fixture-directory>")
	paths, err := filepath.Glob(filepath.Join(os.Args[1], "*.star"))
	require(err == nil && len(paths) > 0, "no fixtures: %v", err)
	for _, path := range paths {
		data, err := os.ReadFile(strings.TrimSuffix(path, ".star") + ".want")
		require(err == nil, "%s: %v", path, err)
		rows := strings.Split(string(data), "\n")
		_, program, err := starlark.SourceProgramOptions(&options, path, nil, func(string) bool { return false })
		require(err == nil, "%s: %v", path, err)
		globals, err := program.Init(&starlark.Thread{}, nil)
		if rows[0] == "fault" {
			require(err != nil && err.Error() == rows[1], "%s: wanted %q, got %v", path, rows[1], err)
		} else {
			require(err == nil, "%s: unexpected fault %v", path, err)
		}
		for _, row := range rows[2:] {
			name, want, found := strings.Cut(row, "\t")
			got := globals[name]
			require(found && got != nil && got.String() == want, "%s: %s wanted %s, got %v", path, name, want, got)
		}
		fmt.Printf("%s: %s; effects and reached objects match\n", filepath.Base(path), rows[0])
	}
	checkHost()
}

func checkHost() {
	thread := &starlark.Thread{}
	globals, err := starlark.ExecFileOptions(&options, thread, "host.star", `def f(c, i, r):
    c[i] |= r`, nil)
	require(err == nil, "host function: %v", err)
	call := func(c *starlark.List, i int, r starlark.Value) error {
		_, err := starlark.Call(thread, globals["f"], starlark.Tuple{c, starlark.MakeInt(i), r}, nil)
		return err
	}
	insert := func(s *starlark.Set, key starlark.Value) { require(s.Insert(key) == nil, "insert %v", key) }
	left, right := starlark.NewSet(2), starlark.NewSet(2)
	const zero, nan = 0x8000000000000000, 0x7ff8000000000042
	insert(left, starlark.Float(math.Float64frombits(zero)))
	insert(left, starlark.Float(math.Float64frombits(nan)))
	insert(right, starlark.MakeInt(0))
	insert(right, starlark.Float(math.Float64frombits(0x7ff8000000000084)))
	insert(right, starlark.MakeInt(2))
	left.Freeze()
	active := right.Iterate()
	defer active.Done()
	cells := starlark.NewList([]starlark.Value{left})
	require(call(cells, 0, right) == nil, "frozen and active set operands")
	result, ok := cells.Index(0).(*starlark.Set)
	require(ok && result != left && result != right && result.Len() == 3 && left.Len() == 2 && right.Len() == 3, "fresh union")
	iter := result.Iterate()
	var v starlark.Value
	for _, word := range []uint64{zero, nan} {
		require(iter.Next(&v), "missing original word")
		f, ok := v.(starlark.Float)
		require(ok && math.Float64bits(float64(f)) == word, "wrong original word: %v", v)
	}
	iter.Done()
	insert(result, starlark.None)
	frozen := starlark.NewList([]starlark.Value{left})
	frozen.Freeze()
	for _, control := range []struct {
		i     int
		r     starlark.Value
		fault string
	}{
		{0, right, "cannot assign to element of frozen list"},
		{1, right, "list index 1 out of range [-1:0]"},
		{0, starlark.None, "unknown binary op: set | NoneType"},
	} {
		err := call(frozen, control.i, control.r)
		require(err != nil && err.Error() == control.fault && frozen.Index(0) == left, "frozen control: %v", err)
	}
	fmt.Println("frozen list/invalid index/mixed fault priority; frozen and active sets preserve exact representative words")
	wide, empty, one := starlark.NewSet(1025), starlark.NewSet(0), starlark.NewSet(1)
	for i := 0; i < 1025; i++ {
		insert(wide, starlark.MakeInt(i))
	}
	insert(one, starlark.MakeInt(1024))
	full := starlark.NewSet(1024)
	for i := 0; i < 1024; i++ {
		insert(full, starlark.MakeInt(i))
	}
	for _, pair := range [][2]*starlark.Set{{wide, empty}, {empty, wide}, {full, one}} {
		list := starlark.NewList([]starlark.Value{pair[0]})
		require(call(list, 0, pair[1]) == nil && list.Index(0).(*starlark.Set).Len() == 1025, "Go uncapped union")
	}
	fmt.Println("wider Go-only: 1,025 left/right snapshots and 1,025 final members with bounded operands")
}
