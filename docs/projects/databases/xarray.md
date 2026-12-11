# Xarray datasets and DataTrees

The Lean model covers the named dimensions, coordinates and group hierarchy of
a concrete subset of Xarray. See the upstream [dataset data model][dataset],
[coordinate terminology][coordinates], [optional indexes][indexes] and [DataTree
alignment and inheritance][tree].

## Dataset vocabulary

| Dataset concept | Lean representation | Meaning |
| --- | --- | --- |
| Ordered axes | `Variable.axes : List Axis` | Each axis pairs a name with a natural-number extent. Axis order belongs to the variable. |
| Positional shape and values | `shapeOf`, `Shape.Index`, `Tensor` | Erase the names, preserving extent order. A value is observed at a tuple of in-bounds positions. |
| Local dimensions | `Dataset.dimensions`, `Dataset.extent?` | Collect dimensions from local data variables and coordinates. The list follows first use, and a valid dataset assigns one extent to each dimension name. |
| Data variables and coordinates | `Dataset.dataVars`, `Dataset.coords` | Separate roles in a shared variable namespace. A dimension coordinate is one-dimensional and named for its axis. Auxiliary coordinates can be scalar or have one or more named axes. |
| Local index | `Dataset.index?` | A dimension coordinate contributes an index when its `indexed` flag is set. An unindexed dimension coordinate still has ordered labels. A dimension can also have no coordinate. |
| Attributes | `Attributes` | Dataset and variable or coordinate metadata, keyed separately from dimensions and variables. |

Variables sharing a dimension can put it at different positions in their
respective axis lists. A scalar has shape `[]` and a single positional index
`()`. A zero extent supplies a `Fin 0` component. This is the concrete positional
convention used by [the static MLIR tensor model][mlir], expressed here in core
Lean so the Formats region has no SSA dependency. Chunking, strides, encodings
and byte spans belong to physical storage and are outside this model.

A dataset is valid when shared extents agree, each variable's axis names are
distinct, data-variable and coordinate names are unique together, dimension
names are reserved for dimension coordinates, and each attribute map has
distinct keys. A dimension coordinate's extent is the number of labels.
Each dataset is parameterized by its data element, dimension label and attribute
value types. A sum type can represent multiple kinds of values.

## DataTree alignment and scope

A `DataTree` has one unnamed root and a local dataset at each node, which can be
empty. A path is a list of child segments from the root. The empty path selects
the root. The empty string, `.`, `..` and strings containing `/` are invalid
segments. Children of a node have distinct names, disjoint from its visible
variable and coordinate names. `DataTree.lookup` selects group paths and
returns the local dataset with its strict ancestors, nearest first. Call
`DataTree.valid` to establish the dataset, naming and alignment invariants.

For each local dimension, a node checks matching dimensions at every ancestor
up to the root. Shared extents must match. When both the node and the ancestor
supply an index for that dimension, their entire label lists must be equal in
position order. For a single pair of indexes this uses a linear number of label
comparisons in the list length, stopping at the first mismatch. Duplicate
labels are allowed. If either side lacks an index, only extents are compared
for that pair. An intermediate node without a dimension or index leaves checks
against more distant ancestors in force. Siblings have no alignment obligation
with one another.

`NodeScope.coordinate?` first consults the local dataset. If the requested
coordinate is absent and the node uses its dimension locally, the nearest
strict ancestor with a matching indexed dimension coordinate supplies it.
This search can cross a node that lacks the dimension or has no index for
it. A local unindexed dimension coordinate is visible at its own node and
takes precedence there. The lookup leaves the local dimension set unchanged.
Auxiliary coordinates, unindexed ancestor labels, data variables and dataset
attributes stay local. A returned indexed coordinate carries its own attributes.

This local-use restriction is the model's boundary on coordinate inheritance.
Full Xarray offers broader inherited views, custom and multi-coordinate
indexes, label selection, reindexing and other operations. This development
covers exact alignment and read-only group and coordinate queries.

## Lean entry points

- [`Defs.lean`][defs] defines shapes, logical tensors, variables, coordinates,
  datasets, tree validity and path scope.
- [`Thms.lean`][thms] proves consequences of dataset validity, axis alignment,
  and scope and root lookup.
- [`Tests.lean`][tests] checks reordered axes, scalar and multi-axis auxiliary
  coordinates, mismatched extents, exact label alignment through multiple
  levels, inherited and unindexed coordinates, and valid and invalid paths.

```sh
lake build --wfail +Silmaril.Formats.Xarray.Defs +Silmaril.Formats.Xarray.Thms +Silmaril.Formats.Xarray.Tests
```

[dataset]: https://docs.xarray.dev/en/stable/user-guide/data-structures.html#dataset
[coordinates]: https://docs.xarray.dev/en/stable/user-guide/data-structures.html#coordinates
[indexes]: https://docs.xarray.dev/en/stable/generated/xarray.Dataset.drop_indexes.html
[tree]: https://docs.xarray.dev/en/stable/user-guide/hierarchical-data.html#alignment-and-coordinate-inheritance
[mlir]: ../../../Silmaril/SSA/MLIR/Tensor/Defs.lean
[defs]: ../../../Silmaril/Formats/Xarray/Defs.lean
[thms]: ../../../Silmaril/Formats/Xarray/Thms.lean
[tests]: ../../../Silmaril/Formats/Xarray/Tests.lean
