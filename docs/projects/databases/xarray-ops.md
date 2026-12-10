# Xarray indexing, selection and alignment

The operations use the existing `Variable`, `Axis`, `Shape.Index`, `Tensor`
and `Dataset` definitions. A tensor is a function on the in-bounds positional
tuples of its shape. [Dataset and coordinate model][model]

## Indexing and selection

`Variable.values` takes a logical index, with one `Fin` component per axis.
`Variable.get?` takes a list of zero-based positions in variable axis order.
It returns `none` for a rank mismatch or any out-of-bounds position.
`Shape.Index.ofPositions?_eq_some_iff` characterizes the checked conversion,
and `Variable.get?_toPositions` relates the two cell lookups. For axes
`[x:2, y:3]`, `get? [1, 2]` reads the logical cell `(1, 2, ())`.

`Variable.isel?` fixes one position on a named axis of a valid variable.
`Dataset.sel?` looks up a data variable of a valid dataset and fixes the
position of a label in its local indexed dimension coordinate. The label must
occur exactly once. A missing axis, invalid position, absent or unindexed
coordinate, or absent or ambiguous label causes the corresponding selection to
return `none`. Both operations remove the selected axis and preserve the order
of the other axes and the variable's attributes. For `y` labels `[20, 10, 30]`,
`sel?` at label `10` selects position `1`. [Xarray indexing][indexing]

## Exact alignment and broadcast

`Dataset.zipExact?` takes one named data variable from each of two valid
datasets. It matches the axes of those variables by name. The index rules
apply to every axis present in both variables.

| Local indexes on that axis | Required agreement |
| --- | --- |
| Both indexed | Equal extents and identical label lists in position order, including repeated labels |
| Neither indexed | Equal extents, with cells paired by position |
| Exactly one indexed | Alignment fails |

An unindexed dimension coordinate counts as absent for this check. Auxiliary
coordinates and dimensions outside the selected variables do not participate.
Incompatible shared axes, invalid datasets, and missing data-variable names
return `none`. Matching a common label at different positions would require
reindexing, which is outside this policy. [Xarray alignment][alignment]

An axis present in only one variable is a broadcast axis for the other. The
output lists the left axes in order, then appends the right-only axes in their
right-hand order. For each output cell, the operation projects the output
tuple to each input's own axis order and applies the supplied cell function.
For example, operands ordered `[x, y]` and `[y, z, x]` produce `[x, y, z]`.
Output position `[1, 2, 0]` reads positions `[1, 2]` and `[2, 0, 1]`.
The returned variable contains axes and values, with empty attributes. The
input datasets supply the coordinates used to validate the alignment.
[Xarray broadcasting by dimension name][broadcasting]

A scalar has the single index `()` (positions `[]`) and broadcasts over every
axis of the other operand. Selecting the only remaining axis yields a scalar.
A zero extent gives an empty set of positions on that axis. Selecting it fails, and
broadcasting can return an empty tensor. Shared extents must match even when
the result would have no cells, so a shared axis of extent zero fails against
an extent of one. Shared singleton axes follow the same equality rule.

## Cell arithmetic and missingness

The cell function chooses arithmetic and missingness. The checked `Int8`
example uses two different policies on the same operands. Decoding to Lean's
unbounded `Int` before addition produces exact `120 + 10 = 130`. Adding as
signed eight-bit values uses wraparound and decodes to `-126`. The in-range
sum `5 + 10` decodes to `15`. The signed eight-bit representation has unit
resolution and range `[-128, 127]`. Real-valued rounding and storage encoding
are outside this model.

With `Option Int8` cells, the checked strict addition policy propagates an
absent operand and returns an exact `Int` when both operands are present. Cell
missingness is represented at the element level. The examples call `get?`
inside `Option.map` on the alignment result. This distinguishes successful
alignment with an out-of-bounds position (`some none`), a valid position with
a missing cell (`some (some none)`), and a present sum
(`some (some (some 130))`). Failed alignment is the outer `none`.

## Lean entry points

- Definitions and public theorem headers. [Defs.lean][defs] · [Thms.lean][thms]
- Checked examples, including mismatched coordinates, reordered and disjoint
  axes, scalar broadcasting, empty axes and arithmetic policies. [Tests.lean][tests]

```sh
lake build --wfail +Silmaril.Formats.Xarray.Ops.Defs +Silmaril.Formats.Xarray.Ops.Thms +Silmaril.Formats.Xarray.Ops.Tests
```

[model]: xarray.md
[indexing]: https://docs.xarray.dev/en/stable/user-guide/indexing.html
[alignment]: https://docs.xarray.dev/en/stable/generated/xarray.align.html
[broadcasting]: https://docs.xarray.dev/en/stable/user-guide/computation.html#broadcasting-by-dimension-name
[defs]: ../../../Silmaril/Formats/Xarray/Ops/Defs.lean
[thms]: ../../../Silmaril/Formats/Xarray/Ops/Thms.lean
[tests]: ../../../Silmaril/Formats/Xarray/Ops/Tests.lean
