// Run against the pinned Go module; paths refer to unchanged Lean fixture sources.
package main

import (
	"fmt"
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
	require(len(os.Args) == 2, "usage: set-staged-index-oracle <fixture-directory>")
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
	cutoff := filepath.Join(os.Args[1], "rhs-cutoff.wide")
	_, program, err := starlark.SourceProgramOptions(&options, cutoff, nil, func(string) bool { return false })
	require(err == nil, "%s: %v", cutoff, err)
	globals, err := program.Init(&starlark.Thread{}, nil)
	require(err == nil && globals["events"].String() == "[1, 2, 10, 11, 1034]", "wide RHS effects: %v", err)
	cells := globals["cells"].(*starlark.List)
	require(cells.Index(0).(*starlark.Set).Len() == 1025 && globals["old"].String() == "set([1.0, -0.0, 7.0])", "wide Go store")
	fmt.Println("wider Go-only RHS cutoff source: reaches the same effects, then Go stores 1,025 distinct members")
}
