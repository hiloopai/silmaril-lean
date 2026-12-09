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
	require(len(os.Args) == 2, "usage: set-index-siblings-oracle <fixture-directory>")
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
	word := func(v starlark.Value) string {
		if f, ok := v.(starlark.Float); ok {
			return fmt.Sprintf("f:%016x", math.Float64bits(float64(f)))
		}
		return v.String()
	}
	thread := &starlark.Thread{}
	insert := func(s *starlark.Set, key starlark.Value) { require(s.Insert(key) == nil, "insert %v", key) }
	wide, full, empty, one := starlark.NewSet(1025), starlark.NewSet(1024), starlark.NewSet(0), starlark.NewSet(1)
	for i := 0; i < 1025; i++ {
		insert(wide, starlark.MakeInt(i))
	}
	for i := 0; i < 1024; i++ {
		insert(full, starlark.MakeInt(i))
	}
	insert(one, starlark.MakeInt(1024))
	for _, mode := range []struct {
		token               string
		words               string
		leftWide, rightWide int
	}{
		{"-", "f:401c000000000000", 1025, 0},
		{"&", "0 f:7ff8000000000084 3", 0, 0},
		{"^", "f:401c000000000000 8", 1025, 1025},
	} {
		globals, err := starlark.ExecFileOptions(&options, thread, "host.star", "def f(c, i, r):\n    c[i] "+mode.token+"= r", nil)
		require(err == nil, "host function: %v", err)
		call := func(c *starlark.List, i int, r starlark.Value) error {
			_, err := starlark.Call(thread, globals["f"], starlark.Tuple{c, starlark.MakeInt(i), r}, nil)
			return err
		}
		left, right := starlark.NewSet(4), starlark.NewSet(4)
		for _, value := range []starlark.Value{starlark.Float(math.Float64frombits(0x8000000000000000)),
			starlark.Float(math.Float64frombits(0x7ff8000000000042)), starlark.Float(7), starlark.MakeInt(3)} {
			insert(left, value)
		}
		for _, value := range []starlark.Value{starlark.MakeInt(8), starlark.MakeInt(0),
			starlark.Float(math.Float64frombits(0x7ff8000000000084)), starlark.MakeInt(3)} {
			insert(right, value)
		}
		left.Freeze()
		active := right.Iterate()
		cells := starlark.NewList([]starlark.Value{left})
		require(call(cells, 0, right) == nil, "%s=: frozen and active set operands", mode.token)
		result, ok := cells.Index(0).(*starlark.Set)
		require(ok && result != left && result != right && left.Len() == 4 && right.Len() == 4, "%s=: fresh result", mode.token)
		require(right.Insert(starlark.None) != nil, "%s=: caller iterator guard was lost", mode.token)
		active.Done()
		iter := result.Iterate()
		var v starlark.Value
		var words []string
		for iter.Next(&v) {
			words = append(words, word(v))
		}
		iter.Done()
		require(strings.Join(words, " ") == mode.words, "%s=: wrong survivor words: %v", mode.token, words)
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
			{0, starlark.None, "unknown binary op: set " + mode.token + " NoneType"},
		} {
			err := call(frozen, control.i, control.r)
			require(err != nil && err.Error() == control.fault && frozen.Index(0) == left, "%s=: frozen control: %v", mode.token, err)
		}
		fmt.Printf("%s=: host frozen/index/mixed fault priority, fresh result, active operands and exact survivor words\n", mode.token)
		checkWide := func(a, b *starlark.Set, n int) {
			l := starlark.NewList([]starlark.Value{a})
			require(call(l, 0, b) == nil && l.Index(0).(*starlark.Set).Len() == n, "%s=: Go uncapped operands/result", mode.token)
		}
		checkWide(wide, empty, mode.leftWide)
		checkWide(empty, wide, mode.rightWide)
		if mode.token == "^" {
			checkWide(full, one, 1025)
		}
		fmt.Printf("%s=: wider Go-only input caps (and distinct final cap for XOR)\n", mode.token)
	}
}
