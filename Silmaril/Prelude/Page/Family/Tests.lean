module

import Silmaril.Prelude.Page.Family.Thms

/-! # Kernel tests for `Silmaril.Prelude.Page.Family`

Checks are run by the Lean kernel:
- `#check` verifies type-correctness.
- `example` with `rfl`-closed goals is a kernel-level equality check.

## Coverage

1. **`PageFamily` instance**: the canonical function page `Fin (2^h) → UInt8`
   is a `PageFamily`.
2. **`FamilyTree` construction**: trees of mixed leaf heights.
3. **Mixed-height kernel example**: a `FamilyTree P 2` with a leaf-at-2 on
   one branch and a node-of-leaves-at-1 on the other.
4. **`get` evaluation**: direct byte reads on a concrete tree.
5. **`PageSeq` construction and read**.
6. **Roundtrip**: `get_eq_toBytes` on a concrete tree.
-/

namespace Silmaril

/-! ## 1. Canonical function-page family -/

/-- The canonical function page `Fin (2^h) → UInt8` forms a `PageFamily`. -/
instance : PageFamily (fun h => Fin (2^h) → UInt8) where
  inst _ := inferInstance  -- resolved from the existing `PageLike (Fin n → UInt8) n` instance

/-! ## 2. Tree construction -/

/-- A height-0 leaf (1 byte). -/
example : FamilyTree (fun h => Fin (2^h) → UInt8) 0 :=
  FamilyTree.leaf (fun _ : Fin 1 => 0x42)

/-- A height-1 leaf (2 bytes). -/
example : FamilyTree (fun h => Fin (2^h) → UInt8) 1 :=
  FamilyTree.leaf (fun _ : Fin 2 => 0x00)

/-- A height-2 node from two height-1 sub-trees (4 bytes). -/
example : FamilyTree (fun h => Fin (2^h) → UInt8) 2 :=
  FamilyTree.node
    (FamilyTree.leaf (fun _ : Fin 2 => 0xAA))
    (FamilyTree.leaf (fun _ : Fin 2 => 0xBB))

/-! ## 3. Mixed-height kernel case -/

-- A `FamilyTree P 2` where the left child is a height-2 leaf and
-- the right child is a height-2 node (with height-1 leaves).
-- This demonstrates that leaves at height 2 and nodes at height 2
-- (carrying height-1 sub-trees) can coexist in the same `FamilyTree P 3`.

/-- Left side: a 4-byte leaf at height 2. -/
def leftLeaf : FamilyTree (fun h => Fin (2^h) → UInt8) 2 :=
  FamilyTree.leaf (fun i : Fin 4 => i.val.toUInt8)

/-- Right side: a 4-byte node at height 2, with two 2-byte leaves at height 1.
    This is structurally different from `leftLeaf` but carries the same number
    of bytes (4). -/
def rightNode : FamilyTree (fun h => Fin (2^h) → UInt8) 2 :=
  FamilyTree.node
    (FamilyTree.leaf (fun i : Fin 2 => (i.val + 4).toUInt8))
    (FamilyTree.leaf (fun i : Fin 2 => (i.val + 6).toUInt8))

/-- A height-3 tree (8 bytes) combining a leaf-at-2 and a node-at-2.
    Mixed leaf heights: `leftLeaf` is a leaf, `rightNode` is a node — both
    at height 2, so they can be `node`'d together at height 3. -/
def mixedTree : FamilyTree (fun h => Fin (2^h) → UInt8) 3 :=
  FamilyTree.node leftLeaf rightNode

-- Type check: 2^3 = 8 bytes at height 3
example : Fin 8 → UInt8 := mixedTree.get

/-! ## 4. Direct byte reads -/

-- `leftLeaf` at height 2: bytes 0,1,2,3 are 0,1,2,3
example : leftLeaf.get ⟨0, by decide⟩ = 0 := rfl
example : leftLeaf.get ⟨1, by decide⟩ = 1 := rfl
example : leftLeaf.get ⟨3, by decide⟩ = 3 := rfl

-- `mixedTree` at height 3: bytes 4..7 come from `rightNode`
-- byte 4 = 0+4=4, byte 5 = 1+4=5, byte 6 = 0+6=6, byte 7 = 1+6=7
example : mixedTree.get ⟨4, by decide⟩ = 4 := rfl
example : mixedTree.get ⟨6, by decide⟩ = 6 := rfl

/-! ## 5. `PageSeq` construction and read -/

def examplePageSeq : PageSeq (fun h => Fin (2^h) → UInt8) 1 3 :=
  { pages := fun i => fun j => (i.val * 2 + j.val).toUInt8 }

-- 3 height-1 pages = 6 bytes; byte 2 is in page 1 at offset 0: val = 1*2+0=2
example : examplePageSeq.get ⟨2, by decide⟩ = 2 := rfl
-- byte 5 is in page 2 at offset 1: val = 2*2+1=5
example : examplePageSeq.get ⟨5, by decide⟩ = 5 := rfl

/-! ## 6. Roundtrip: `get_eq_toBytes` -/

-- For `leftLeaf`, `get` and `toBytes` agree at position 2.
example :
    (leftLeaf.toBytes)[2]'(by simp [FamilyTree.length_toBytes]) =
    leftLeaf.get ⟨2, by decide⟩ := by
  exact FamilyTree.get_eq_toBytes leftLeaf ⟨2, by decide⟩

-- `length_toBytes` for `mixedTree`: 2^3 = 8
example : mixedTree.toBytes.length = 8 := FamilyTree.length_toBytes mixedTree

-- `length_toBytes` for `PageSeq`: 3 * 2^1 = 6
example : examplePageSeq.toBytes.length = 6 := PageSeq.length_toBytes examplePageSeq

end Silmaril
