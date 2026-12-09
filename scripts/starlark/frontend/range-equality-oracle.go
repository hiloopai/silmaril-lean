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

func requireRange(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func main() {
	requireRange(len(os.Args) == 2, "usage: range-equality-oracle <fixture-directory>")
	files, err := filepath.Glob(filepath.Join(os.Args[1], "*.star"))
	requireRange(err == nil && len(files) != 0, "no source fixtures: %v", err)
	opts := syntax.FileOptions{}
	shared, wider, checked := 0, 0, 0
	for _, path := range files {
		want, err := os.ReadFile(strings.TrimSuffix(path, ".star") + ".want")
		requireRange(err == nil, "%s: %v", path, err)
		rows := strings.Split(string(want), "\n")
		requireRange(len(rows) == 4, "%s: invalid expectation", path)
		_, program, err := starlark.SourceProgramOptions(&opts, path, nil, func(string) bool { return false })
		requireRange(err == nil, "%s: intake failed: %v", path, err)
		globals, err := program.Init(&starlark.Thread{}, nil)
		message := ""
		if err != nil {
			message = err.Error()
		}
		requireRange(message == rows[1], "%s: error wanted %q, got %q", path, rows[1], message)
		for i, name := range []string{"out", "events"} {
			got := fmt.Sprint(globals[name])
			requireRange(got == rows[i+2], "%s: %s wanted %q, got %q", path, name, rows[i+2], got)
		}
		switch rows[0] {
		case "shared":
			shared++
		case "wider-go":
			wider++
		case "checked-domain":
			checked++
		default:
			panic("bad tag")
		}
		fmt.Printf("%s: %s; out=%s events=%s error=%q\n", filepath.Base(path), rows[0], rows[2], rows[3], message)
	}
	fmt.Printf("%d shared default-profile, %d wider Go, and %d checked-domain pin controls passed\n", shared, wider, checked)
}
