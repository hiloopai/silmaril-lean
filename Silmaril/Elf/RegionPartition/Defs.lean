module

public import Silmaril.Prelude.Bytes.Defs

/-! # Region partitions of ELF bytes: fixture-scoped helpers

The ELF region-partition experiment (`docs/projects/elf-region-partition.md`)
writes an untrusted manifest outside Lean. It has an ordered primary token
partition, a branch/leaf tree over the tokens, and overlapping views. The
generated fixture modules under `Silmaril.Elf.RegionPartition.Fixture` restate
the tree as named `KBytes` content definitions and check them against the
file bytes in the kernel.

These definitions use only the landed `KBytes` API. When the generic tagged
byte tree core (hiloopai/silmaril-lean#7452) lands, `leafWidths` corresponds to
`TBytes.widths`, and the placement facts in `Thms` correspond to `placedCheck`.
The fixture can then stack on that core instead of these helpers.
-/

@[expose] public section

namespace Silmaril.Elf.RegionPartition

/-- The lengths of a rope's leaves, left to right. In a fixture tree, each leaf is
one primary token, so this is the manifest's token width list. -/
def leafWidths : KBytes → List Nat
  | .leaf n _ => [n]
  | .node _ l r => leafWidths l ++ leafWidths r

end Silmaril.Elf.RegionPartition
