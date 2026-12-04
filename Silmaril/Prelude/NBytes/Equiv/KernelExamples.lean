module

import Silmaril.Prelude.NBytes.Equiv.Thms

/-! # Kernel regressions for `NBytes` equivalence and normal form

All checked by the kernel via `decide +kernel`.

## What these examples demonstrate

1. **Equal denotation, different structure** — the core motivation for `≈`.
2. **Normal form** — `normalize` produces the expected flat single-byte tree.
3. **Idempotence** — applying `normalize` twice gives the same result as once.
4. **Empty / zero / unary cases** — boundary conditions.
5. **Chunk-boundary independence** — same bytes split differently are equivalent.
-/

open Silmaril Silmaril.NBytes Silmaril.NTree

-- ---------------------------------------------------------------------------
-- 1. Equal denotation, structurally different trees
-- ---------------------------------------------------------------------------

/-- A two-byte leaf and two single-byte leaves denote the same bytes. -/
example :
    -- 0xBEEF little-endian: bytes [0xEF, 0xBE]
    let t1 : NBytes := NTree.leaf (2, 0xBEEF)
    -- split into two separate single-byte leaves
    let t2 : NBytes := NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2
    t1.toList = t2.toList := by decide +kernel

/-- A nested two-level tree and a flat one-level tree denote the same bytes. -/
example :
    let left  : NBytes := NTree.branch [NTree.leaf (1, 0x01), NTree.leaf (1, 0x02)] [1, 1] 2
    let right : NBytes := NTree.branch [NTree.leaf (2, 0x0304)] [2] 2
    let nested : NBytes := NTree.branch [left, right] [2, 2] 4
    let flat   : NBytes := NTree.branch
      [NTree.leaf (1, 0x01), NTree.leaf (1, 0x02), NTree.leaf (1, 0x04), NTree.leaf (1, 0x03)]
      [1, 1, 1, 1] 4
    nested.toList = flat.toList := by decide +kernel

-- ---------------------------------------------------------------------------
-- 2. normalize produces a flat single-byte tree
-- ---------------------------------------------------------------------------

/-- `NBytes.Equiv` is defined on the toList equality, independent of `≈` notation. -/
example :
    NBytes.Equiv (NTree.leaf (2, 0xBEEF))
      (NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2) := by
  decide +kernel

/-- `Q.mk` sends equivalent trees to the same quotient element. -/
example :
    NBytes.Q.mk (NTree.leaf (2, 0xBEEF)) =
    NBytes.Q.mk (NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2) :=
  NBytes.Q.sound (by decide +kernel)

/-- `normalize` of a two-byte leaf is a flat 2-child branch. -/
example :
    NBytes.normalize (NTree.leaf (2, 0xBEEF)) =
    NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2 := by decide +kernel

/-- `normalize` of a flat branch of single-byte leaves is a structurally identical tree. -/
example :
    let t : NBytes := NTree.branch [NTree.leaf (1, 0xAA), NTree.leaf (1, 0xBB)] [1, 1] 2
    NBytes.normalize t = t := by decide +kernel

/-- `normalize` of a nested tree is the same flat branch as `normalize` of an equivalent flat tree. -/
example :
    let nested : NBytes := NTree.branch
      [NTree.branch [NTree.leaf (1, 0x01), NTree.leaf (1, 0x02)] [1, 1] 2,
       NTree.leaf (2, 0x0304)]
      [2, 2] 4
    let flat : NBytes := NTree.branch
      [NTree.leaf (1, 0x01), NTree.leaf (1, 0x02), NTree.leaf (2, 0x0304)]
      [1, 1, 2] 4
    NBytes.normalize nested = NBytes.normalize flat := by decide +kernel

-- ---------------------------------------------------------------------------
-- 3. Idempotence
-- ---------------------------------------------------------------------------

/-- Applying `normalize` twice to a two-byte leaf gives the same result as once. -/
example :
    let t : NBytes := NTree.leaf (2, 0xBEEF)
    NBytes.normalize (NBytes.normalize t) = NBytes.normalize t := by decide +kernel

/-- Applying `normalize` twice to a nested tree gives the same result as once. -/
example :
    let t : NBytes := NTree.branch
      [NTree.leaf (1, 0xAA), NTree.branch [NTree.leaf (1, 0xBB), NTree.leaf (1, 0xCC)] [1, 1] 2]
      [1, 2] 3
    NBytes.normalize (NBytes.normalize t) = NBytes.normalize t := by decide +kernel

-- ---------------------------------------------------------------------------
-- 4. Empty / zero / unary boundary cases
-- ---------------------------------------------------------------------------

/-- `normalize` of the empty tree is the empty branch. -/
example : NBytes.normalize NBytes.empty = NTree.branch [] [] 0 := by decide +kernel

/-- `normalize` of a zero-byte leaf is the empty branch. -/
example : NBytes.normalize (NTree.leaf (0, 42)) = NTree.branch [] [] 0 := by decide +kernel

/-- `normalize` of a single-byte tree is a one-child flat branch. -/
example :
    NBytes.normalize (NTree.leaf (1, 0xAB)) = NTree.branch [NTree.leaf (1, 0xAB)] [1] 1 := by
  decide +kernel

/-- A unary branch containing a single-byte leaf normalizes correctly. -/
example :
    let t : NBytes := NTree.branch [NTree.leaf (1, 0x42)] [1] 1
    NBytes.normalize t = t := by decide +kernel

-- ---------------------------------------------------------------------------
-- 5. Chunk-boundary independence (packed-chunk identity ≠ byte identity)
-- ---------------------------------------------------------------------------

/-- Three bytes packed as one three-byte leaf vs. three single-byte leaves: same toList. -/
example :
    let packed : NBytes := NTree.leaf (3, 0xABCDEF)
    let split  : NBytes := NTree.branch
      [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xCD), NTree.leaf (1, 0xAB)] [1, 1, 1] 3
    packed.toList = split.toList := by decide +kernel

/-- `normalize` collapses different chunk boundaries to the same form. -/
example :
    let packed : NBytes := NTree.leaf (3, 0xABCDEF)
    let split1 : NBytes := NTree.branch
      [NTree.leaf (1, 0xEF), NTree.leaf (2, 0xABCD)] [1, 2] 3
    let split2 : NBytes := NTree.branch
      [NTree.leaf (2, 0xCDEF), NTree.leaf (1, 0xAB)] [2, 1] 3
    NBytes.normalize packed = NBytes.normalize split1 ∧
    NBytes.normalize packed = NBytes.normalize split2 := by decide +kernel

-- ---------------------------------------------------------------------------
-- 6. normalize_wf: the canonical tree is always well-formed
-- ---------------------------------------------------------------------------

example : (NBytes.normalize NBytes.empty).wf = true := by decide +kernel
example : (NBytes.normalize (NTree.leaf (3, 0xABCDEF))).wf = true := by decide +kernel
example :
    let t : NBytes := NTree.branch
      [NTree.leaf (1, 0xAA), NTree.leaf (2, 0xBBCC)] [1, 2] 3
    (NBytes.normalize t).wf = true := by decide +kernel
