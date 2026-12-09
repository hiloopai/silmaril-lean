// Run inside the pinned Go module against the unchanged Lean fixture inputs.
package main

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

func requireFail(ok bool, format string, args ...any) {
	if !ok {
		panic(fmt.Sprintf(format, args...))
	}
}

func main() {
	requireFail(len(os.Args) == 2, "usage: fail-oracle <fixture-directory>")
	paths, err := filepath.Glob(filepath.Join(os.Args[1], "*.star"))
	requireFail(err == nil && len(paths) != 0, "no failure fixtures: %v", err)
	counts := map[string]int{}
	for _, path := range paths {
		name := filepath.Base(path)
		want, err := os.ReadFile(strings.TrimSuffix(path, ".star") + ".want")
		requireFail(err == nil, "%s: %v", path, err)
		rows := strings.Split(string(want), "\n")
		requireFail(len(rows) == 4, "%s: malformed expectation", path)
		tag := rows[0]
		wantMessage, err := hex.DecodeString(rows[1])
		requireFail(err == nil, "%s: malformed message bytes: %v", path, err)
		counts[tag]++
		_, program, err := starlark.SourceProgramOptions(&syntax.FileOptions{}, path, nil, func(string) bool { return false })
		if tag == "invalid" {
			requireFail(err != nil && strings.HasSuffix(err.Error(), ": "+string(wantMessage)),
				"%s: wrong intake error: %v", path, err)
			fmt.Printf("%s: invalid; intake error=%q\n", name, wantMessage)
			continue
		}
		requireFail((tag == "shared" || tag == "wider") && err == nil, "%s: bad tag %q or intake error %v", path, tag, err)
		globals, err := program.Init(&starlark.Thread{}, nil)
		requireFail(err != nil && bytes.Equal([]byte(err.Error()), wantMessage), "%s: incorrect failure bytes", path)
		requireFail(globals["out"] == nil, "%s: failing call published a result", path)
		requireFail(fmt.Sprint(globals["events"]) == rows[2], "%s: reached events %v, want %s", path, globals["events"], rows[2])
		switch name {
		case "corpus_empty.star":
			requireFail(globals["x"] == nil, "%s: reached the suffix after fail()", path)
		case "inside_loop.star":
			xs := globals["xs"].(*starlark.List)
			requireFail(xs.String() == "[1]", "%s: fail changed iterated list", path)
			err = xs.Append(starlark.MakeInt(11))
			requireFail(err == nil && xs.String() == "[1, 11]", "%s: nested loop guards did not retire: %v", path, err)
		}
		if len(wantMessage) <= 100 {
			fmt.Printf("%s: %s; events=%s error=%q\n", name, tag, rows[2], wantMessage)
		} else {
			fmt.Printf("%s: %s; events=%s error size=%d bytes\n", name, tag, rows[2], len(wantMessage))
		}
	}
	fmt.Printf("%d shared, %d wider Go, and %d invalid source controls passed\n", counts["shared"], counts["wider"], counts["invalid"])
}
