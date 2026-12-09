// Run from the pinned starlark-go checkout. The fixtures arrive from Lean.
package main

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
	"slices"
	"strconv"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

type fixture struct {
	Name          string
	Source        string
	Accepts       bool
	Module        *moduleControl
	Loader        *loaderControl
	BranchTests   [][4]int32
	ListDisplays  [][4]int32
	TupleDisplays [][4]int32
	HeaderFormals [][4]int32
}

type moduleControl struct {
	StringLoads map[string]map[string]string
	Phase       string
	Want        string
	FloatBits   string
	Events      string
	Bindings    map[string]*string
	Store       *storeControl
}

type loaderControl struct {
	Phase     string
	Want      string
	Events    string
	FloatBits string
	Sources   map[string]string
	Requests  []string
	Preload   string
	Marker    string
	Wrapper   string
	ListAlias string
	Tuple     *tupleControl
	Published []string
	Prints    []string
	Store     *storeControl
}

type storeControl struct {
	Trace      string
	Contents   string
	Released   bool
	ValueAlias bool
	Numeric    bool
}

func floatEncoding(f starlark.Float) string {
	if math.IsNaN(float64(f)) {
		return "nan"
	}
	return strconv.FormatUint(math.Float64bits(float64(f)), 10)
}

func numericStoreItem(value starlark.Value) (string, error) {
	switch value := value.(type) {
	case starlark.Int:
		return value.String(), nil
	case starlark.Float:
		return "float(" + floatEncoding(value) + ")", nil
	default:
		return "", fmt.Errorf("want a numeric store item, got %v", value)
	}
}

func numericStoreContents(target starlark.Value) (string, error) {
	switch target := target.(type) {
	case *starlark.List:
		items := make([]string, 0, target.Len())
		for i := 0; i < target.Len(); i++ {
			item, err := numericStoreItem(target.Index(i))
			if err != nil {
				return "", err
			}
			items = append(items, item)
		}
		return "[" + strings.Join(items, ", ") + "]", nil
	case *starlark.Dict:
		items := make([]string, 0, target.Len())
		for _, entry := range target.Items() {
			item, err := numericStoreItem(entry[1])
			if err != nil {
				return "", err
			}
			items = append(items, entry[0].String()+": "+item)
		}
		return "{" + strings.Join(items, ", ") + "}", nil
	default:
		return "", fmt.Errorf("want a list or dictionary store, got %v", target)
	}
}

func checkReachedStore(globals starlark.StringDict, thread *starlark.Thread, control *storeControl) error {
	if control == nil {
		return nil
	}
	events, ok := globals["events"].(*starlark.List)
	if !ok || events.String() != control.Trace || thread.CallStackDepth() != 0 {
		return fmt.Errorf("want events %s and an empty call stack, got %v at depth %d",
			control.Trace, globals["events"], thread.CallStackDepth())
	}
	target := globals["target"]
	switch target.(type) {
	case *starlark.List, *starlark.Dict:
	default:
		return fmt.Errorf("want a reached store container, got %v", target)
	}
	if target != globals["alias"] {
		return fmt.Errorf("want target and alias to share a container, got %v and %v", target, globals["alias"])
	}
	var contents string
	if control.Numeric {
		var err error
		contents, err = numericStoreContents(target)
		if err != nil {
			return err
		}
	} else {
		contents = target.String()
	}
	if contents != control.Contents {
		return fmt.Errorf("want reached store %s, got %s", control.Contents, contents)
	}
	var value *starlark.List
	if control.ValueAlias {
		var item starlark.Value
		switch target := target.(type) {
		case *starlark.List:
			if target.Len() == 1 {
				item = target.Index(0)
			}
		case *starlark.Dict:
			if target.Len() == 1 {
				item = target.Items()[0][1]
			}
		}
		value, ok = item.(*starlark.List)
		if !ok || value != globals["value"] {
			return fmt.Errorf("want the target's value to alias %v, got %v", globals["value"], item)
		}
	}
	if control.Released {
		var err error
		switch target := target.(type) {
		case *starlark.List:
			err = target.Append(starlark.None)
		case *starlark.Dict:
			err = target.SetKey(starlark.String("probe"), starlark.None)
		}
		if err != nil {
			return fmt.Errorf("store left an iterator guard active: %w", err)
		}
		if value != nil {
			if err := value.Append(starlark.None); err != nil {
				return fmt.Errorf("store left a list value's iterator guard active: %w", err)
			}
		}
	}
	return nil
}

func checkFloatOut(value starlark.Value, want string) error {
	f, ok := value.(starlark.Float)
	if !ok {
		return fmt.Errorf("want float out, got %v", value)
	}
	if bits := floatEncoding(f); bits != want {
		return fmt.Errorf("want float out encoding %s, got %s", want, bits)
	}
	return nil
}

func checkStorePublication(globals starlark.StringDict, want, floatBits string) error {
	if floatBits != "" {
		if err := checkFloatOut(globals["out"], floatBits); err != nil {
			return err
		}
	} else if !isInteger(globals["out"], want) {
		return fmt.Errorf("want out = %s, got %v", want, globals["out"])
	}
	return checkFrozenStore(globals)
}

func checkFrozenStore(globals starlark.StringDict) error {
	var err error
	switch target := globals["target"].(type) {
	case *starlark.List:
		err = target.Append(starlark.None)
	case *starlark.Dict:
		err = target.SetKey(starlark.String("probe"), starlark.None)
	}
	if err == nil || !strings.Contains(err.Error(), "frozen") {
		return fmt.Errorf("want the published target to reject mutation as frozen, got %v", err)
	}
	return nil
}

type tupleControl struct {
	AliasName      string
	AliasPositions []int
	DictAlias      *dictAliasControl
	SharedLists    [][]int
}

type dictAliasControl struct {
	Position int
	Keys     []string
}

func isInteger(value starlark.Value, want string) bool {
	integer, ok := value.(starlark.Int)
	return ok && integer.String() == want
}

func checkLoadedTuple(globals starlark.StringDict, want string, control tupleControl) error {
	out, ok := globals["out"].(starlark.Tuple)
	if !ok || out.String() != want {
		return fmt.Errorf("want out = %s, got %v", want, globals["out"])
	}
	for _, positions := range control.SharedLists {
		if len(positions) < 2 {
			return fmt.Errorf("a tuple alias check needs at least two positions, got %v", positions)
		}
		first := positions[0]
		if first < 0 || first >= out.Len() {
			return fmt.Errorf("tuple alias index %d is out of range", first)
		}
		list, ok := out.Index(first).(*starlark.List)
		if !ok {
			return fmt.Errorf("want tuple element %d to be a list, got %v", first, out.Index(first))
		}
		if err := checkTupleAliases(out, list, positions[1:]); err != nil {
			return err
		}
	}
	if control.AliasName == "" {
		return nil
	}
	original, ok := globals[control.AliasName].(*starlark.List)
	if !ok {
		return fmt.Errorf("want %s to be a list, got %v", control.AliasName, globals[control.AliasName])
	}
	if err := checkTupleAliases(out, original, control.AliasPositions); err != nil {
		return err
	}
	if alias := control.DictAlias; alias != nil {
		return checkDictAliases(out, original, *alias)
	}
	return nil
}

func checkDictAliases(out starlark.Tuple, original *starlark.List, alias dictAliasControl) error {
	if alias.Position < 0 || alias.Position >= out.Len() {
		return fmt.Errorf("dictionary position %d is out of range", alias.Position)
	}
	dict, ok := out.Index(alias.Position).(*starlark.Dict)
	if !ok {
		return fmt.Errorf("want tuple element %d to be a dictionary, got %v", alias.Position, out.Index(alias.Position))
	}
	for _, key := range alias.Keys {
		value, found, err := dict.Get(starlark.String(key))
		if err != nil || !found || value != original {
			return fmt.Errorf("want %q to alias %v, got %v (found %t, error %v)", key, original, value, found, err)
		}
	}
	if err := dict.SetKey(starlark.String("probe"), starlark.None); err == nil || !strings.Contains(err.Error(), "frozen") {
		return fmt.Errorf("want the published dictionary to be frozen, got %v", err)
	}
	return nil
}

func checkTupleAliases(out starlark.Tuple, original *starlark.List, positions []int) error {
	for _, index := range positions {
		if index < 0 || index >= out.Len() || out.Index(index) != original {
			return fmt.Errorf("want tuple element %d to alias list %v, got %v", index, original, out)
		}
	}
	if err := original.Append(starlark.None); err == nil || !strings.Contains(err.Error(), "frozen") {
		return fmt.Errorf("want the published alias to be frozen, got %v", err)
	}
	return nil
}

func checkNodeSpans(file *syntax.File, want [][4]int32, locate func(syntax.Node) []syntax.Node) error {
	var got [][4]int32
	syntax.Walk(file, func(node syntax.Node) bool {
		for _, located := range locate(node) {
			start, end := located.Span()
			// Go's empty tuple reports the closing token, not the half-open end.
			if tuple, ok := located.(*syntax.TupleExpr); ok && tuple.Lparen.IsValid() {
				end.Col++
			}
			got = append(got, [4]int32{start.Line, start.Col, end.Line, end.Col})
		}
		return true
	})
	if !slices.Equal(got, want) {
		return fmt.Errorf("want spans %v, got %v", want, got)
	}
	return nil
}

func branchTestNodes(node syntax.Node) []syntax.Node {
	if branch, ok := node.(*syntax.IfStmt); ok {
		return []syntax.Node{branch.Cond}
	}
	return nil
}

func formalNodes(node syntax.Node) []syntax.Node {
	if function, ok := node.(*syntax.DefStmt); ok {
		nodes := make([]syntax.Node, 0, len(function.Params))
		for _, parameter := range function.Params {
			nodes = append(nodes, parameter)
		}
		return nodes
	}
	return nil
}

func listDisplayNodes(node syntax.Node) []syntax.Node {
	if display, ok := node.(*syntax.ListExpr); ok {
		return displayNodes(display, display.List)
	}
	return nil
}

func tupleDisplayNodes(node syntax.Node) []syntax.Node {
	// A nonempty parenthesized tuple is a ParenExpr over a bare TupleExpr.
	switch display := node.(type) {
	case *syntax.ParenExpr:
		if tuple, ok := display.X.(*syntax.TupleExpr); ok && !tuple.Lparen.IsValid() {
			return displayNodes(display, tuple.List)
		}
	case *syntax.TupleExpr:
		if display.Lparen.IsValid() {
			return displayNodes(display, display.List)
		}
	}
	return nil
}

func displayNodes(display syntax.Node, elements []syntax.Expr) []syntax.Node {
	nodes := make([]syntax.Node, 1, len(elements)+1)
	nodes[0] = display
	for _, element := range elements {
		nodes = append(nodes, element)
	}
	return nodes
}

func checkEvents(globals starlark.StringDict, want string) error {
	if want == "" {
		return nil
	}
	events, ok := globals["events"].(*starlark.List)
	if !ok || events.String() != want {
		return fmt.Errorf("want events %s, got %v", want, globals["events"])
	}
	return nil
}

func checkModule(file *syntax.File, control moduleControl) error {
	program, err := starlark.FileProgram(file, func(string) bool { return false })
	if control.Phase == "validation" {
		if err != nil && strings.Contains(err.Error(), control.Want) {
			return nil
		}
		return fmt.Errorf("want validation error containing %q, got %v", control.Want, err)
	}
	if err != nil {
		return fmt.Errorf("unexpected validation error: %w", err)
	}

	thread := new(starlark.Thread)
	if len(control.StringLoads) > 0 {
		thread.Load = func(_ *starlark.Thread, label string) (starlark.StringDict, error) {
			entries, ok := control.StringLoads[label]
			if !ok {
				return nil, fmt.Errorf("unexpected string input label %q", label)
			}
			bindings := make(starlark.StringDict, len(entries))
			for name, value := range entries {
				bindings[name] = starlark.String(value)
			}
			return bindings, nil
		}
	}
	globals, err := program.Init(thread, nil)
	if err := checkReachedStore(globals, thread, control.Store); err != nil {
		return err
	}
	if err := checkEvents(globals, control.Events); err != nil {
		return err
	}
	for name, want := range control.Bindings {
		value := globals[name]
		if want == nil {
			if value != nil {
				return fmt.Errorf("want %s unbound, got %v", name, value)
			}
		} else if value == nil || value.String() != *want {
			return fmt.Errorf("want %s bound to %s, got %v", name, *want, value)
		}
	}
	if control.Phase == "runtime" {
		if err != nil && strings.Contains(err.Error(), control.Want) && globals["out"] == nil {
			return nil
		}
		return fmt.Errorf("want runtime error containing %q with out unbound, got error %v and out %v",
			control.Want, err, globals["out"])
	}
	if control.Phase != "publication" {
		return fmt.Errorf("unknown module phase %q", control.Phase)
	}
	if err != nil {
		return fmt.Errorf("unexpected runtime error: %w", err)
	}
	globals.Freeze()
	if control.Store != nil {
		return checkStorePublication(globals, control.Want, control.FloatBits)
	}
	if control.FloatBits != "" {
		return checkFloatOut(globals["out"], control.FloatBits)
	}
	if !isInteger(globals["out"], control.Want) {
		return fmt.Errorf("want out to be integer %s, got %v", control.Want, globals["out"])
	}
	return nil
}

func checkLoader(file *syntax.File, parseError error, control loaderControl) error {
	if control.Phase == "parse" {
		if parseError != nil && strings.Contains(parseError.Error(), control.Want) {
			return nil
		}
		return fmt.Errorf("want parse error containing %q, got %v", control.Want, parseError)
	}
	if parseError != nil {
		return fmt.Errorf("unexpected parse error: %w", parseError)
	}

	program, err := starlark.FileProgram(file, func(string) bool { return false })
	if control.Phase == "validation" {
		if err != nil && strings.Contains(err.Error(), control.Want) {
			return nil
		}
		return fmt.Errorf("want validation error containing %q, got %v", control.Want, err)
	}
	if err != nil {
		return fmt.Errorf("unexpected validation error: %w", err)
	}

	var requested, published, prints []string
	cache := make(map[string]starlark.StringDict)
	print := func(_ *starlark.Thread, message string) { prints = append(prints, message) }
	var load func(*starlark.Thread, string) (starlark.StringDict, error)
	load = func(_ *starlark.Thread, label string) (starlark.StringDict, error) {
		requested = append(requested, label)
		if exports, ok := cache[label]; ok {
			return exports, nil
		}
		source, ok := control.Sources[label]
		if !ok {
			return nil, fmt.Errorf("unexpected label %q", label)
		}
		exports, err := starlark.ExecFileOptions(&syntax.FileOptions{}, &starlark.Thread{Load: load, Print: print},
			label+".star", []byte(source), nil)
		if err == nil {
			cache[label] = exports
			published = append(published, label)
		}
		return exports, err
	}
	if control.Preload != "" {
		if _, err := load(nil, control.Preload); err != nil {
			return fmt.Errorf("preload %q: %w", control.Preload, err)
		}
	}
	thread := &starlark.Thread{Load: load, Print: print}
	globals, err := program.Init(thread, nil)
	if err := checkReachedStore(globals, thread, control.Store); err != nil {
		return err
	}
	if err := checkEvents(globals, control.Events); err != nil {
		return err
	}
	if !slices.Equal(requested, control.Requests) {
		return fmt.Errorf("want load order %v, got %v", control.Requests, requested)
	}
	if control.Published != nil && !slices.Equal(published, control.Published) {
		return fmt.Errorf("want loaded publications %v, got %v", control.Published, published)
	}
	if control.Prints != nil && !slices.Equal(prints, control.Prints) {
		return fmt.Errorf("want printed effects %v, got %v", control.Prints, prints)
	}
	if control.Phase == "runtime" {
		marker := globals["marker"]
		markerMatches := marker == nil && control.Marker == "" || isInteger(marker, control.Marker)
		if err != nil && strings.Contains(err.Error(), control.Want) && globals["out"] == nil && markerMatches {
			return nil
		}
		return fmt.Errorf("want error containing %q with out unbound and marker %q, got %v and %v",
			control.Want, control.Marker, err, globals)
	}
	if control.Phase != "publication" {
		return fmt.Errorf("unknown loader phase %q", control.Phase)
	}
	if err != nil {
		return fmt.Errorf("unexpected runtime error: %w", err)
	}
	globals.Freeze()
	if control.Store != nil {
		return checkStorePublication(globals, control.Want, control.FloatBits)
	}
	wantCount := 1
	if control.Wrapper != "" {
		wantCount++
		if _, ok := globals[control.Wrapper].(*starlark.Function); !ok {
			return fmt.Errorf("want wrapper function %s, got %v", control.Wrapper, globals)
		}
	}
	if control.ListAlias != "" {
		item, ok := globals[control.ListAlias].(*starlark.List)
		if len(globals) != wantCount+1 || !ok || item.Len() == 0 ||
			globals["out"] != item || item.String() != control.Want ||
			item.SetIndex(0, item.Index(0)) == nil {
			return fmt.Errorf("want out and %s to share frozen list %s, got %v", control.ListAlias, control.Want, globals)
		}
		return nil
	}
	if control.Tuple != nil {
		if control.Tuple.AliasName != "" {
			wantCount++
		}
		if len(globals) != wantCount {
			return fmt.Errorf("want %d globals, got %v", wantCount, globals)
		}
		return checkLoadedTuple(globals, control.Want, *control.Tuple)
	}
	if len(globals) != wantCount || !isInteger(globals["out"], control.Want) {
		return fmt.Errorf("want out = %s among %d globals, got %v", control.Want, wantCount, globals)
	}
	return nil
}

func main() {
	var fixtures []fixture
	if err := json.NewDecoder(os.Stdin).Decode(&fixtures); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	if len(fixtures) == 0 {
		fmt.Fprintln(os.Stderr, "no Starlark frontend fixtures")
		os.Exit(1)
	}
	failed := false
	modules := 0
	loaders := 0
	for _, f := range fixtures {
		file, err := (&syntax.FileOptions{}).Parse(f.Name+".star", []byte(f.Source), 0)
		if (err == nil) != f.Accepts {
			fmt.Fprintf(os.Stderr, "%s: want Go acceptance %t, got %v\n", f.Name, f.Accepts, err)
			failed = true
			continue
		}
		if f.Module != nil {
			modules++
			if err != nil {
				fmt.Fprintf(os.Stderr, "%s: module control needs a Go syntax tree: %v\n", f.Name, err)
				failed = true
				continue
			}
			if err := checkModule(file, *f.Module); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
		if f.Loader != nil {
			loaders++
			if err := checkLoader(file, err, *f.Loader); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
		if f.BranchTests != nil {
			if err := checkNodeSpans(file, f.BranchTests, branchTestNodes); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
		if f.ListDisplays != nil {
			if err := checkNodeSpans(file, f.ListDisplays, listDisplayNodes); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
		if f.TupleDisplays != nil {
			if err := checkNodeSpans(file, f.TupleDisplays, tupleDisplayNodes); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
		if f.HeaderFormals != nil {
			if err := checkNodeSpans(file, f.HeaderFormals, formalNodes); err != nil {
				fmt.Fprintf(os.Stderr, "%s: %v\n", f.Name, err)
				failed = true
			}
		}
	}
	spreads, err := checkGoSpreadControls()
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		failed = true
	}
	loops, err := checkGoLoopControls()
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		failed = true
	}
	if failed {
		os.Exit(1)
	}
	fmt.Printf("Pinned Go matched %d parse expectations, %d module observations, %d loader controls, and %d Go-only controls\n",
		len(fixtures), modules, loaders, spreads+loops)
}
