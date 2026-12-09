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
	return starlark.ExecFileOptions(opts, &starlark.Thread{Name: "set-membership"}, path, read(path), nil)
}

func value(globals starlark.StringDict, name string) []byte {
	text, ok := starlark.AsString(globals[name])
	require(ok, "%s is not a string", name)
	return []byte(text)
}

func effects(globals starlark.StringDict, want string) {
	got := globals["events"]
	require(got != nil && got.String() == want, "effects: got %v, want %s", got, want)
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
		require(err == nil && bytes.Equal(value(globals, "out"), read(filepath.Join(dir, "shadow.bytes"))),
			"lexical set, opts Set=%t: %v", opts.Set, err)
	}
	fmt.Println("zero-options rejection and both lexical-shadowing controls passed")
	globals, err := run(path, enabled)
	require(err == nil, "%v", err)
	effects(globals, "[1, 2, 4, 3]")
	for _, name := range strings.Fields(string(read(filepath.Join(dir, "globals.txt")))) {
		got := value(globals, name)
		require(bytes.Equal(got, read(filepath.Join(dir, name+".bytes"))), "%s differs from checked bytes: %q", name, got)
		fmt.Printf("%s: %q matches\n", name, got)
	}
	faults, err := filepath.Glob(filepath.Join(dir, "faults", "*.star"))
	require(err == nil && len(faults) == 12, "fault fixtures: %v", err)
	for _, path := range faults {
		stem := strings.TrimSuffix(path, ".star")
		name := filepath.Base(stem)
		globals, err := run(path, enabled)
		wantEvents := string(read(stem + ".events"))
		_, profileErr := os.Stat(stem + ".profile")
		require(profileErr == nil || os.IsNotExist(profileErr), "%s: %v", name, profileErr)
		label := "shared fault"
		if profileErr == nil {
			label = "checked-only key restriction"
		}
		diag, diagErr := os.ReadFile(stem + ".diag")
		if diagErr == nil {
			require(err != nil && err.Error() == string(diag), "%s: got %v, want %q", name, err, diag)
			require(globals["result"] == nil && globals["out"] == nil && globals["after"] == nil,
				"%s: assignment or next statement ran", name)
			effects(globals, wantEvents)
			fmt.Printf("%s (%s): Go error %q; reached %s\n", name, label, diag, wantEvents)
		} else {
			require(profileErr == nil && os.IsNotExist(diagErr) && err == nil, "%s: %v / %v", name, diagErr, err)
			got := value(globals, "out")
			require(bytes.Equal(got, read(stem+".bytes")), "%s: differing Go bytes", name)
			wantEvents = strings.TrimSuffix(wantEvents, "]") + ", 9]"
			effects(globals, wantEvents)
			fmt.Printf("%s (%s): Go returns %q; reached %s\n", name, label, got, wantEvents)
		}
	}
}
