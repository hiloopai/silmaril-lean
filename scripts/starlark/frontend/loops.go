package main

import (
	"fmt"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

// These controls use Go mutation syntax outside the checked UTF-8 grammar.
// Program.Init leaves partial globals mutable, so a host write after the
// failing loop can observe release of the same iterator guard.
func checkGoLoopControls() (int, error) {
	cases := []struct {
		name, setup, edit, errorText string
	}{
		{"list", "[1, 2]", "alias.append(3)", "cannot append to list during iteration"},
		{"dict", "{'first': 1, 'second': 2}", "alias['late'] = 3", "cannot insert into hash table during iteration"},
	}
	for _, control := range cases {
		source := fmt.Sprintf(`items = %s
alias = items
def walk():
    for item in items:
        %s
out = walk()
`, control.setup, control.edit)
		_, program, err := starlark.SourceProgramOptions(&syntax.FileOptions{}, control.name+"-guard.star", source,
			func(string) bool { return false })
		if err != nil {
			return 0, err
		}
		thread := new(starlark.Thread)
		globals, err := program.Init(thread, nil)
		if err == nil || !strings.Contains(err.Error(), control.errorText) || globals["out"] != nil ||
			globals["items"] != globals["alias"] || thread.CallStackDepth() != 0 {
			return 0, fmt.Errorf("%s iterator guard: got %v with globals %v", control.name, err, globals)
		}
		switch items := globals["items"].(type) {
		case *starlark.List:
			if items.Len() != 2 || items.Append(starlark.MakeInt(3)) != nil {
				return 0, fmt.Errorf("list guard left the wrong state after failure: %v", items)
			}
		case *starlark.Dict:
			if items.Len() != 2 || items.SetKey(starlark.String("late"), starlark.MakeInt(3)) != nil {
				return 0, fmt.Errorf("dict guard left the wrong state after failure: %v", items)
			}
		default:
			return 0, fmt.Errorf("unknown residual iterable %v", items)
		}
	}
	unpacks, err := checkGoUnpackControls()
	return len(cases) + unpacks, err
}

// An escaped reader exposes the locals after Program.Init unwinds. This
// control uses nested definitions and mutation outside the shared text profile.
func checkGoUnpackControls() (int, error) {
	cases := []struct {
		name, item, errorText, bindings string
	}{
		{"outer", "[5, badChild]", "too few values to unpack (got 2, want 3)", "(1, 2, 3, 4)"},
		{"nested", "[5, badChild, 7]", "too few values to unpack (got 1, want 2)", "(5, 2, 3, 4)"},
	}
	for _, control := range cases {
		source := fmt.Sprintf(`def walk():
    def read():
        return (a, b, c, d)
    observers.append(read)
    for a, [b, c], d in rows:
        events.append(read())
    events.append("tail")
badChild = [6]
bad = %s
rows = [[1, [2, 3], 4], bad, [8, [9, 10], 11]]
observers = []
events = []
out = walk()
`, control.item)
		_, program, err := starlark.SourceProgramOptions(&syntax.FileOptions{}, control.name+"-unpack.star", source,
			func(string) bool { return false })
		if err != nil {
			return 0, err
		}
		thread := new(starlark.Thread)
		globals, err := program.Init(thread, nil)
		if err == nil || !strings.Contains(err.Error(), control.errorText) || globals["out"] != nil ||
			thread.CallStackDepth() != 0 {
			return 0, fmt.Errorf("%s unpack: got %v with globals %v", control.name, err, globals)
		}
		observers, ok := globals["observers"].(*starlark.List)
		if !ok || observers.Len() != 1 {
			return 0, fmt.Errorf("%s unpack: missing escaped reader", control.name)
		}
		bindings, err := starlark.Call(thread, observers.Index(0), nil, nil)
		events, ok := globals["events"].(*starlark.List)
		if err != nil || bindings.String() != control.bindings || !ok || events.String() != "[(1, 2, 3, 4)]" {
			return 0, fmt.Errorf("%s unpack: got bindings %v, events %v, error %v",
				control.name, bindings, globals["events"], err)
		}
		for _, name := range []string{"rows", "bad", "badChild"} {
			items, ok := globals[name].(*starlark.List)
			if !ok || items.Append(starlark.None) != nil {
				return 0, fmt.Errorf("%s unpack: %s is still guarded", control.name, name)
			}
		}
	}
	return len(cases), nil
}
