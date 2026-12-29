module

import Silmaril.Prelude.NBytes.Equiv.Thms

/-! # Kernel regressions for `NBytes` equivalence and normal form

Denotational equality (`toList = toList`, `NBytes.Equiv`, `List Nat` equality) is checked
by `decide +kernel`.  Structural equality `normalize a = normalize b` is derived via
`NBytes.equiv_iff_normalize_eq.mp`.  Idempotence uses `NBytes.normalize_idempotent`.

## Why not `rfl` or `decide +kernel` for structural NTree equality?

`NBytes.normalize` calls `NBytes.leafBytes`, a plain (non-`@[reducible]`) `def`.
- `rfl` uses the elaborator's reducible-transparency mode, which will not unfold plain defs.
- `decide +kernel` uses kernel-level reduction but requires a `Decidable` instance for the
  goal type.  `NTree` carries no global `DecidableEq`, so it cannot be used either.

We therefore prove structural equality `normalize a = normalize b` indirectly:

  `equiv_iff_normalize_eq : NBytes.Equiv a b ↔ normalize a = normalize b`

and confirm `NBytes.Equiv a b` by `decide +kernel` on `List Nat`.

## What these examples demonstrate

1. **Equal denotation, different structure** — the core motivation for denotational equiv.
2. **`NBytes.Equiv` and `Q.mk`** — the quotient API.
3. **Normal form** — `normalize` produces the unique canonical representative per class.
4. **Idempotence** — `normalize ∘ normalize = normalize`.
5. **Empty / zero / unary cases** — boundary conditions.
6. **Chunk-boundary independence** — packed-byte identity ≠ byte-sequence identity.
7. **`normalize_wf`** — the canonical tree is always well-formed.
-/

open Silmaril Silmaril.NBytes Silmaril.NTree

-- ---------------------------------------------------------------------------
-- 1. Equal denotation, structurally different trees
-- (toList returns List Nat; decide +kernel works)
-- ---------------------------------------------------------------------------

/-- A two-byte leaf and two single-byte leaves denote the same bytes. -/
example :
    -- 0xBEEF little-endian: bytes [0xEF, 0xBE]
    let t1 : NBytes := NTree.leaf (NBytes.rawPayload 2 0xBEEF)
    -- split into two separate single-byte leaves
    let t2 : NBytes := NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2
    t1.toList = t2.toList := by decide +kernel

/-- A nested two-level tree and a flat one-level tree denote the same bytes. -/
example :
    let left  : NBytes := NTree.branch [NTree.leaf (NBytes.rawPayload 1 0x01), NTree.leaf (NBytes.rawPayload 1 0x02)] [1, 1] 2
    let right : NBytes := NTree.branch [NTree.leaf (NBytes.rawPayload 2 0x0304)] [2] 2
    let nested : NBytes := NTree.branch [left, right] [2, 2] 4
    let flat   : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0x01), NTree.leaf (NBytes.rawPayload 1 0x02), NTree.leaf (NBytes.rawPayload 1 0x04), NTree.leaf (NBytes.rawPayload 1 0x03)]
      [1, 1, 1, 1] 4
    nested.toList = flat.toList := by decide +kernel

-- ---------------------------------------------------------------------------
-- 2. NBytes.Equiv and Q.mk (quotient API)
-- (NBytes.Equiv is @[reducible], so Decidable from List Nat equality)
-- ---------------------------------------------------------------------------

/-- `NBytes.Equiv` is defined on the toList equality, independent of `≈` notation. -/
example :
    NBytes.Equiv (NTree.leaf (NBytes.rawPayload 2 0xBEEF))
      (NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2) := by
  decide +kernel

/-- `Q.mk` sends equivalent trees to the same quotient element. -/
example :
    NBytes.Q.mk (NTree.leaf (NBytes.rawPayload 2 0xBEEF)) =
    NBytes.Q.mk (NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2) :=
  NBytes.Q.sound (by decide +kernel)

-- ---------------------------------------------------------------------------
-- 3. Normal form: normalize maps each equivalence class to one representative
--
-- `equiv_iff_normalize_eq : NBytes.Equiv a b ↔ normalize a = normalize b`
-- ---------------------------------------------------------------------------

/-- Two byte-equivalent trees have the same normal form. -/
example :
    NBytes.normalize (NTree.leaf (NBytes.rawPayload 2 0xBEEF)) =
    NBytes.normalize (NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2) :=
  NBytes.equiv_iff_normalize_eq.mp (by decide +kernel)

/-- normalize produces the expected byte sequence for a two-byte leaf. -/
example : (NBytes.normalize (NTree.leaf (NBytes.rawPayload 2 0xBEEF))).toList = [0xEF, 0xBE] := by decide +kernel

/-- A flat single-byte branch is in normal form: its normalized toList equals its own toList. -/
example :
    let t : NBytes := NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xAA), NTree.leaf (NBytes.rawPayload 1 0xBB)] [1, 1] 2
    (NBytes.normalize t).toList = t.toList := by decide +kernel

/-- A nested tree and an equivalent flat tree have the same normal form. -/
example :
    let nested : NBytes := NTree.branch
      [NTree.branch [NTree.leaf (NBytes.rawPayload 1 0x01), NTree.leaf (NBytes.rawPayload 1 0x02)] [1, 1] 2,
       NTree.leaf (NBytes.rawPayload 2 0x0304)]
      [2, 2] 4
    let flat : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0x01), NTree.leaf (NBytes.rawPayload 1 0x02), NTree.leaf (NBytes.rawPayload 2 0x0304)]
      [1, 1, 2] 4
    NBytes.normalize nested = NBytes.normalize flat :=
  NBytes.equiv_iff_normalize_eq.mp (by decide +kernel)

-- ---------------------------------------------------------------------------
-- 4. Idempotence (NBytes.normalize_idempotent)
-- ---------------------------------------------------------------------------

/-- Applying `normalize` twice to a two-byte leaf gives the same result as once. -/
example :
    let t : NBytes := NTree.leaf (NBytes.rawPayload 2 0xBEEF)
    NBytes.normalize (NBytes.normalize t) = NBytes.normalize t :=
  NBytes.normalize_idempotent _

/-- Applying `normalize` twice to a nested tree gives the same result as once. -/
example :
    let t : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0xAA), NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xBB), NTree.leaf (NBytes.rawPayload 1 0xCC)] [1, 1] 2]
      [1, 2] 3
    NBytes.normalize (NBytes.normalize t) = NBytes.normalize t :=
  NBytes.normalize_idempotent _

-- ---------------------------------------------------------------------------
-- 5. Empty / zero / unary boundary cases
-- ---------------------------------------------------------------------------

/-- `normalize` of the empty tree yields an empty byte sequence. -/
example : (NBytes.normalize NBytes.empty).toList = [] := by decide +kernel

/-- `normalize` of a zero-byte leaf yields an empty byte sequence. -/
example : (NBytes.normalize (NTree.leaf (NBytes.rawPayload 0 42))).toList = [] := by decide +kernel

/-- `normalize` of a single-byte leaf yields `[b % 256]`. -/
example : (NBytes.normalize (NTree.leaf (NBytes.rawPayload 1 0xAB))).toList = [0xAB] := by decide +kernel

/-- A unary branch containing a single-byte leaf: its normal form has the same bytes. -/
example :
    let t : NBytes := NTree.branch [NTree.leaf (NBytes.rawPayload 1 0x42)] [1] 1
    (NBytes.normalize t).toList = t.toList := by decide +kernel

/-! Equivalence and normalization continue to use the denotation when a cache is malformed. -/

example :
    let malformed : NBytes :=
      NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xAA),
        NTree.leaf (NBytes.rawPayload 1 0xBB)] [1, 1] 999
    malformed.wf = false ∧ malformed.toList = [0xAA, 0xBB] ∧
      (NBytes.normalize malformed).toList = [0xAA, 0xBB] := by decide +kernel

-- ---------------------------------------------------------------------------
-- 6. Chunk-boundary independence (packed-chunk identity ≠ byte identity)
-- ---------------------------------------------------------------------------

/-- Three bytes packed as one three-byte leaf vs. three single-byte leaves: same bytes. -/
example :
    let packed : NBytes := NTree.leaf (NBytes.rawPayload 3 0xABCDEF)
    let split  : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xCD), NTree.leaf (NBytes.rawPayload 1 0xAB)] [1, 1, 1] 3
    packed.toList = split.toList := by decide +kernel

/-- `normalize` collapses different chunk boundaries to the same form. -/
example :
    let packed : NBytes := NTree.leaf (NBytes.rawPayload 3 0xABCDEF)
    let split1 : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 2 0xABCD)] [1, 2] 3
    let split2 : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 2 0xCDEF), NTree.leaf (NBytes.rawPayload 1 0xAB)] [2, 1] 3
    NBytes.normalize packed = NBytes.normalize split1 ∧
    NBytes.normalize packed = NBytes.normalize split2 :=
  ⟨NBytes.equiv_iff_normalize_eq.mp (by decide +kernel),
   NBytes.equiv_iff_normalize_eq.mp (by decide +kernel)⟩

-- ---------------------------------------------------------------------------
-- 7. normalize_wf: the canonical tree is always well-formed
-- (Bool = Bool; decide +kernel works)
-- ---------------------------------------------------------------------------

example : (NBytes.normalize NBytes.empty).wf = true := by decide +kernel
example : (NBytes.normalize (NTree.leaf (NBytes.rawPayload 3 0xABCDEF))).wf = true := by decide +kernel
example :
    let t : NBytes := NTree.branch
      [NTree.leaf (NBytes.rawPayload 1 0xAA), NTree.leaf (NBytes.rawPayload 2 0xBBCC)] [1, 2] 3
    (NBytes.normalize t).wf = true := by decide +kernel
