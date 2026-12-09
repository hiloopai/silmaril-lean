# Lean HDD proof ergonomics

This follow-up is intentionally disjoint from the HDD generator and SQLite fixture. It
provides `Silmaril.Machine.HDD.Ergonomics.Tactic` and an independently importable route-fact
example.

## `hdd_route` v1

`@[hdd_fact]` records a kernel-checked theorem in Lean's persistent environment extension.
Imported declarations are visible to a client that imports the fact module, so a generated
tree module does not need to expose its implementation definitions. A focused proof can use

```lean
by
  hdd_route using route_Tile_01_00000000
```

The tactic elaborates to kernel-checked rewrites with `assumption` or `omega` for side
conditions. `hdd_slice using [f₁, f₂, …]` applies a compact contained chain. The independent
test copies the six-step shape of the real `source_00000107_00` route, so its proof body is
one `hdd_slice` invocation. `hdd_route` without a name is intended for a module with one
active fact. It reports an empty registry and reports an ambiguous registry when several facts
are imported. Explicit `using` resolves that case. A range crossing a branch is handled by
applying the left and right route facts in a short `calc`, with `Tree.readRange_branch_cross`
as the compositional equation. It does not unfold a whole file, decode bytes, or invoke an
external oracle.

The selective-import test is [Tactic.lean](../../Silmaril/Machine/HDD/Ergonomics/Tactic.lean),
[RouteFacts.lean](../../Silmaril/Machine/HDD/Ergonomics/RouteFacts.lean), and
[Tests.lean](../../Silmaril/Machine/HDD/Ergonomics/Tests.lean).
The copied route is in [ContainedFacts.lean](../../Silmaril/Machine/HDD/Ergonomics/ContainedFacts.lean),
and missing-name and ambiguous-registry behavior is checked in [Negative.lean](../../Silmaril/Machine/HDD/Ergonomics/Negative.lean).

The targeted exact-head validation command is

```sh
docker run --rm --network host -v "$PWD:/workspaces/silmaril" \
  -w /workspaces/silmaril silmaril-lean-ergonomics \
  lake build --wfail \
  Silmaril.Machine.HDD.Ergonomics.Tactic \
  Silmaril.Machine.HDD.Ergonomics.ContainedFacts \
  Silmaril.Machine.HDD.Ergonomics.Tests \
  Silmaril.Machine.HDD.Ergonomics.Negative
```

## Baseline measurements

The actual 1 KiB fixture source on pull request [#7424](https://github.com/hiloopai/silmaril-lean/pull/7424)
has these proof shapes before migration.

| theorem | source lines | shape |
| --- | ---: | --- |
| `firstLeaf_range` | 15 | `rw` for the file bound, then three named route equations |
| `secondLeaf_range` | 16 | the same three route equations plus an `omega` span fact |
| `source_00000107_00` | 23 | five repeated branch rewrites, four explicit capacity equalities, and arithmetic normalization |
| `firstPage` | 4 | one generic page theorem followed by `decide +kernel` |
| `crossLeaf` | 3 | concrete `decide +kernel` |

The first generated leaf is 939 Lean lines and its metadata is 368 TOML lines. The current
store metadata is a separate `Store.toml` with three branch entries and a registry path. The
registry binds `source_00000107_00` to page 107 in `Leaf_00000003`, where the source theorem
starts at absolute offset 11264 and uses the local 1024-byte range. This is a contained
across-branch route in the generated tree. The v1 tactic can consume each named route fact,
but it does not yet synthesize the five-step chain or the final `readClipped` equality.
These observations came from the branch object and did not modify that branch.

## Notation evaluation

`KBytes.leaf` already accepts compact decimal and hexadecimal `Nat` numerals, and its length
field makes the little-endian interpretation explicit. The existing `b"..."` literal offers
exact `\xHH` escapes and proves its canonical length through `KBytes.Literal`. A base64 surface
syntax would need an explicit little-endian byte order and a canonical decoded length before
it could be admitted as a checked term. It is therefore a syntax experiment for a later
change, not part of this v1.

`KBytes.ofChunks` is already a deterministic left-balanced tree with one `Nat` per chunk and
kernel theorems for well-formedness, length, and byte-list equality. A sparse HDD tree keeps
explicit `.zero` subtrees and names every nonzero leaf. A new balanced-tree macro would need
to preserve those exact names and ranges, so this follow-up records the choice rather than
adding a second tree representation.

## Generator migration design

After the generator and fixture pull requests land, the generator can migrate each file tree
to one versioned TOML document by default.

```toml
schema = "silmaril.lean-hdd"
schema_version = 2
kind = "store_tree"
name = "SqliteS1024"
page_log = 10
leaf_bytes = 32768
logical_bytes = 1208128
root_module = "Generated.LeanHdd.SqliteS1024"

[[zero]]
start_page = 1180
end_page = 2048

[[leaf]]
name = "Leaf_00000000"
module = "Generated.LeanHdd.SqliteS1024.Leaf_00000000"
start_page = 0
end_page = 32
start_byte = 0
end_byte = 32768
```

The `Store` directory remains metadata for the external artifact and provenance. The v2
document keeps uniform sector and leaf geometry, ordered zero ranges, and an ordered leaf
module map with byte and page ranges. Exact-byte size and hash fields remain required. Readers
must accept v1 per-file metadata and v2 per-tree metadata during the compatibility window,
then make the selected schema version explicit in diagnostics. The migration belongs in a
follow-on change after generator and fixture merges.
