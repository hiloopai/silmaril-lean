// Pinned Starlark-Go byte-element control for string.elems.
package main

import (
	"fmt"
	"os"
	"slices"

	"go.starlark.net/starlark"
)

func main() {
	thread := &starlark.Thread{Name: "string elems byte control"}
	for _, input := range []string{"é🙂", "Aé🙂z", ""} {
		method, err := starlark.String(input).Attr("elems")
		if err != nil {
			panic(err)
		}
		value, err := starlark.Call(thread, method, nil, nil)
		if err != nil {
			panic(err)
		}
		seq, ok := value.(starlark.Indexable)
		if !ok {
			panic("string.elems is not indexable")
		}

		indexed := make([]int, seq.Len())
		for i := 0; i < seq.Len(); i++ {
			fragment, ok := seq.Index(i).(starlark.String)
			if !ok || len(fragment) != 1 {
				panic("string.elems index is not one byte")
			}
			indexed[i] = int(string(fragment)[0])
		}

		iterated := make([]int, 0, seq.Len())
		iter := value.(starlark.Iterable).Iterate()
		var item starlark.Value
		for iter.Next(&item) {
			fragment, ok := item.(starlark.String)
			if !ok || len(fragment) != 1 {
				panic("string.elems iteration is not one byte")
			}
			iterated = append(iterated, int(string(fragment)[0]))
		}
		iter.Done()

		fmt.Printf("%q len=%d index=%v iter=%v\n", input, seq.Len(), indexed, iterated)
	}
	if len(os.Args) == 2 {
		checkSource(thread, os.Args[1])
	}
}

func checkSource(thread *starlark.Thread, source string) {
	globals, err := starlark.ExecFile(thread, source, nil, nil)
	if err != nil {
		panic(err)
	}
	if globals["ok"] != starlark.True || globals["fields"] == globals["again"] {
		panic("source observations differ")
	}
	for _, check := range []struct {
		name string
		want []int
	}{
		{"fields", []int{65, 195, 169, 240, 159, 153, 130, 122}},
		{"empty", nil},
		{"ascii", []int{65, 90}},
		{"raw_fields", []int{169}},
	} {
		list := globals[check.name].(*starlark.List)
		bytes := make([]int, list.Len())
		for i := range bytes {
			fragment, ok := list.Index(i).(starlark.String)
			if !ok || len(fragment) != 1 {
				panic("source result is not a one-byte string")
			}
			bytes[i] = int(fragment[0])
		}
		if !slices.Equal(bytes, check.want) {
			panic(fmt.Sprintf("%s: got %v, want %v", check.name, bytes, check.want))
		}
		fmt.Printf("%s bytes=%v repr=%s\n", check.name, bytes, list)
	}
	fmt.Printf("raw type=%s repr=%s\n", globals["raw"].Type(), globals["raw"])
}
