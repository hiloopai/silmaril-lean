// Run in the clean pinned module using the exact UTF-8 fixtures from Lean.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func requireInline(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func main() {
	requireInline(len(os.Args) == 2, "usage: inline-def-oracle <fixture-directory>")
	files, err := filepath.Glob(filepath.Join(os.Args[1], "*.star"))
	requireInline(err == nil && len(files) != 0, "no source fixtures: %v", err)
	opts := syntax.FileOptions{}
	counts := map[string]int{}
	for _, path := range files {
		want, err := os.ReadFile(strings.TrimSuffix(path, ".star") + ".want")
		requireInline(err == nil, "%s: %v", path, err)
		rows := strings.Split(string(want), "\n")
		requireInline(len(rows) == 4, "%s: invalid expectation", path)
		kind, expected := rows[0], rows[1]
		_, program, err := starlark.SourceProgramOptions(&opts, path, nil, func(string) bool { return false })
		counts[kind]++
		if kind == "invalid" {
			requireInline(err != nil && strings.HasSuffix(err.Error(), ": "+expected),
				"%s: intake rejection wanted %q, got %v", path, expected, err)
			fmt.Printf("%s: invalid; intake error=%q\n", filepath.Base(path), expected)
			continue
		}
		requireInline(kind == "shared" || kind == "wider", "%s: bad tag %q", path, kind)
		requireInline(err == nil, "%s: intake failed: %v", path, err)
		globals, err := program.Init(&starlark.Thread{}, nil)
		message := ""
		if err != nil {
			message = err.Error()
		}
		requireInline(message == expected, "%s: error wanted %q, got %q", path, expected, message)
		for i, name := range []string{"out", "events"} {
			got := fmt.Sprint(globals[name])
			requireInline(got == rows[i+2], "%s: %s wanted %q, got %q", path, name, rows[i+2], got)
		}
		// A default fault prevents publication; a reached guard or body fault
		// after a call must not be mistaken for a failed definition.
		if kind == "shared" {
			switch filepath.Base(path) {
			case "default_fault.star", "staged_lambda_guard.star":
				requireInline(err != nil && globals["f"] == nil, "%s: failed definition became visible", path)
			case "arm_fault.star", "guard_fault.star", "loop_fault.star", "loop_iter_fault.star", "call_body_fault.star",
				"inner_default_fault.star", "reenter.star", "corpus_float.star", "head_fault.star", "iterable_fault.star",
				"mutation_guard.star", "yield_default_fault.star":
				requireInline(err != nil && globals["f"] != nil, "%s: reached fault lost the earlier definition", path)
			case "staged_lambda_fault.star", "staged_lambda_cutoff.star":
				requireInline(err != nil && globals["make"] != nil && globals["out"] == nil,
					"%s: failed closure creation lost its maker or published a result", path)
			case "inner_body_fault.star":
				requireInline(err != nil && globals["f"] != nil && globals["child"] != nil,
					"%s: reached body fault lost a published closure", path)
			}
		}
		fmt.Printf("%s: %s; out=%s events=%s error=%q\n", filepath.Base(path), kind, rows[2], rows[3], message)
	}
	fmt.Printf("%d shared, %d wider Go, and %d invalid source controls passed\n",
		counts["shared"], counts["wider"], counts["invalid"])
}
