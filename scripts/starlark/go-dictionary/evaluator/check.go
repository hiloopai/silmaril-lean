// Run from the pinned starlark-go checkout with the Lean fixture JSON on stdin.
package main

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
	"strings"

	"go.starlark.net/starlark"
	"go.starlark.net/syntax"
)

type fixture struct {
	Name   string
	Source string
	Oracle string
}

func loadFixture(_ *starlark.Thread, name string) (starlark.StringDict, error) {
	if name != "fixture" {
		return nil, fmt.Errorf("unexpected load %q", name)
	}
	frozen := starlark.NewDict(0)
	frozen.Freeze()
	return starlark.StringDict{"frozen": frozen}, nil
}

func render(value starlark.Value) string {
	switch value := value.(type) {
	case starlark.Float:
		return fmt.Sprintf("f64:%d", math.Float64bits(float64(value)))
	case *starlark.Dict:
		items := value.Items()
		parts := make([]string, len(items))
		for i, pair := range items {
			parts[i] = render(pair[0]) + ": " + render(pair[1])
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case starlark.Tuple:
		parts := make([]string, len(value))
		for i, item := range value {
			parts[i] = render(item)
		}
		if len(parts) == 1 {
			return "(" + parts[0] + ",)"
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case *starlark.List:
		parts := make([]string, value.Len())
		for i := range parts {
			parts[i] = render(value.Index(i))
		}
		return "[" + strings.Join(parts, ", ") + "]"
	default:
		return value.String()
	}
}

func observe(fixture fixture) string {
	globals, err := starlark.ExecFileOptions(&syntax.FileOptions{}, &starlark.Thread{Load: loadFixture}, "checked-dict.star", fixture.Source, nil)
	if err != nil {
		switch {
		case strings.Contains(err.Error(), `key "missing" not in dict`):
			return "missing key"
		case strings.Contains(err.Error(), "cannot insert into frozen hash table"):
			return "frozen write"
		case strings.Contains(err.Error(), "unhashable type: list"):
			return "unhashable list"
		default:
			return err.Error()
		}
	}
	value, ok := globals["out"]
	if !ok {
		return "missing output"
	}
	return render(value)
}

func main() {
	var fixtures []fixture
	if err := json.NewDecoder(os.Stdin).Decode(&fixtures); err != nil {
		panic(err)
	}
	if len(fixtures) == 0 {
		panic("no fixtures")
	}
	for _, fixture := range fixtures {
		got := observe(fixture)
		if got != fixture.Oracle {
			panic(fmt.Sprintf("%s: got %q, want %q", fixture.Name, got, fixture.Oracle))
		}
		fmt.Printf("PASS %s: %s\n", fixture.Name, got)
	}
}
