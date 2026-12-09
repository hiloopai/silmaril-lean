// Run against the pinned module using the exact UTF-8 fixtures from Lean.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func requireNest(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func main() {
	requireNest(len(os.Args) == 2, "usage: nested-def-oracle <fixture-directory>")
	files, err := filepath.Glob(filepath.Join(os.Args[1], "*.star"))
	requireNest(err == nil && len(files) != 0, "no source fixtures: %v", err)
	opts := syntax.FileOptions{}
	shared, wider := 0, 0
	for _, path := range files {
		want, err := os.ReadFile(strings.TrimSuffix(path, ".star") + ".want")
		requireNest(err == nil, "%s: %v", path, err)
		rows := strings.Split(string(want), "\n")
		requireNest(len(rows) == 4, "%s: invalid expectation", path)
		_, program, err := starlark.SourceProgramOptions(&opts, path, nil, func(string) bool { return false })
		requireNest(err == nil, "%s: intake failed: %v", path, err)
		globals, err := program.Init(&starlark.Thread{}, nil)
		message := ""
		if err != nil {
			message = err.Error()
		}
		requireNest(message == rows[1], "%s: error wanted %q, got %q", path, rows[1], message)
		for i, name := range []string{"out", "events"} {
			got := fmt.Sprint(globals[name])
			requireNest(got == rows[i+2], "%s: %s wanted %q, got %q", path, name, rows[i+2], got)
		}
		switch rows[0] {
		case "shared":
			shared++
		case "wider":
			wider++
		default:
			panic("bad tag")
		}
		fmt.Printf("%s: %s; out=%s events=%s error=%q\n", filepath.Base(path), rows[0], rows[2], rows[3], message)
	}
	fmt.Printf("%d shared default-profile and %d wider Go controls passed\n", shared, wider)
}
