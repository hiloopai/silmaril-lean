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

func read(path string) []byte {
	b, err := os.ReadFile(path)
	require(err == nil, "%s: %v", path, err)
	return b
}

func run(path string, opts *syntax.FileOptions) (starlark.StringDict, error) {
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-constructor"}, path, read(path), nil)
}

// Host observation of ordered member spellings, not the spelling of the set
// itself and not an assertion about checked Starlark iteration.
func members(v starlark.Value) string {
	set, ok := v.(*starlark.Set)
	require(ok, "expected Go set, got %T", v)
	it := set.Iterate()
	defer it.Done()
	var parts []string
	var member starlark.Value
	for it.Next(&member) {
		parts = append(parts, member.String())
	}
	return strings.Join(parts, "\n")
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
		gs, err := run(filepath.Join(dir, "shadow.star"), opts)
		require(err == nil && gs["out"] == starlark.MakeInt(17), "lexical set, opts Set=%t: %v", opts.Set, err)
	}
	gs, err := run(path, enabled)
	require(err == nil, "explicit opt-in: %v", err)
	require(gs["ctor"] == starlark.Universe["set"] && gs["alias"] == gs["ordered"] &&
		gs["empty"] != gs["from_default"] && gs["kind"] == starlark.String("set"), "constructor, alias, or allocation identity")
	require(gs["shadowed"] == starlark.MakeInt(19) && gs["events"].String() == "[1, 2]", "parameter shadowing or effects")
	fmt.Println("default rejection; lexical shadowing under both options; opt-in, identity, and callee/operand effects")
	for _, name := range []string{"empty", "ordered", "spread", "from_default", "from_body", "at_limit", "grown"} {
		got := members(gs[name])
		require(got == string(read(filepath.Join(dir, name+".members"))), "%s: differing member bytes %q", name, got)
		fmt.Printf("%s: ordered member bytes match (%q)\n", name, got)
	}
	faults, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(faults) == 9, "fault fixtures: %v", err)
	for _, path := range faults {
		stem := strings.TrimSuffix(path, ".star")
		gs, err := run(path, enabled)
		wantEvents := string(read(stem + ".events"))
		diag, diagErr := os.ReadFile(stem + ".diag")
		name := filepath.Base(stem)
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", name, err, diag)
			require(gs["out"] == nil && gs["after"] == nil, "%s: assignment or next statement ran", name)
			fmt.Printf("%s: Go error %q, reached events %s\n", name, diag, wantEvents)
		} else {
			require(os.IsNotExist(diagErr), "%s: %v", name, diagErr)
			require(err == nil, "%s: Go error %v", name, err)
			got := members(gs["out"])
			require(got == string(read(stem+".members")), "%s: differing member bytes %q", name, got)
			wantEvents = strings.TrimSuffix(wantEvents, "]") + ", 9]"
			fmt.Printf("%s: checked-profile fault only; Go members %q, events %s\n", name, got, wantEvents)
		}
		require(gs["events"] != nil && gs["events"].String() == wantEvents, "%s: reached Go effects: %v", name, gs["events"])
	}
}
