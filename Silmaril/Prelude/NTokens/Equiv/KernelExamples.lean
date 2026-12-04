module

import Silmaril.Prelude.NTokens.Equiv.Thms

/-! # Kernel regressions for `NTokens` equivalence and normal form

Denotation equality (`toList = toList`, comparing `List τ`) uses `decide +kernel`.
Structural equality (`normalize x = y`, comparing `NTree τ`) uses `rfl`: the kernel
reduces both sides to the same closed value.  `NTree τ` does not carry a global
`DecidableEq` instance (it would clash with `NBytes`), so `decide +kernel` is not
available for `NTree`-valued propositions here.

## What these examples demonstrate

1. **Equal denotation, different structure** — the core motivation for denotational equiv.
2. **Normal form** — `normalize` produces the expected flat single-token tree.
3. **Idempotence** — applying `normalize` twice gives the same result as once.
4. **Empty / zero / unary cases** — boundary conditions.
5. **Branching-structure independence** — same tokens in different tree shapes are equivalent.
-/

open Silmaril Silmaril.NTokens Silmaril.NTree

-- ---------------------------------------------------------------------------
-- 1. Equal denotation, structurally different trees
-- (toList returns List Nat; decide +kernel works for List-equality)
-- ---------------------------------------------------------------------------

/-- A flat branch and a nested branch holding the same tokens are equivalent. -/
example :
    let flat   : NTokens Nat := NTree.branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3
    let nested : NTokens Nat :=
      NTree.branch
        [NTree.branch [leaf 1, leaf 2] [1, 1] 2, leaf 3]
        [2, 1] 3
    flat.toList = nested.toList := by decide +kernel

/-- A unary wrapper and a bare leaf denote the same single-token sequence. -/
example :
    let bare    : NTokens Nat := leaf 42
    let wrapped : NTokens Nat := NTree.branch [leaf 42] [1] 1
    bare.toList = wrapped.toList := by decide +kernel

-- ---------------------------------------------------------------------------
-- 2. normalize produces a flat single-token tree (rfl: both sides reduce)
-- ---------------------------------------------------------------------------

/-- `normalize` of a bare leaf is a one-child flat branch. -/
example :
    NTokens.normalize (NTree.leaf (42 : Nat)) =
    NTree.branch [NTree.leaf 42] [1] 1 := rfl

/-- `normalize` of a flat 3-token branch is structurally the same. -/
example :
    let t : NTokens Nat := NTree.branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3
    NTokens.normalize t = t := rfl

/-- `normalize` of a nested tree and an equivalent flat tree are equal. -/
example :
    let nested : NTokens Nat :=
      NTree.branch [NTree.branch [leaf 1, leaf 2] [1, 1] 2, leaf 3] [2, 1] 3
    let flat : NTokens Nat := NTree.branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3
    NTokens.normalize nested = NTokens.normalize flat := rfl

-- ---------------------------------------------------------------------------
-- 3. Idempotence (rfl: both sides reduce to same closed value)
-- ---------------------------------------------------------------------------

/-- Applying `normalize` twice to a bare leaf gives the same result as once. -/
example :
    let t : NTokens Nat := leaf 42
    NTokens.normalize (NTokens.normalize t) = NTokens.normalize t := rfl

/-- Applying `normalize` twice to a nested tree gives the same result as once. -/
example :
    let t : NTokens Nat :=
      NTree.branch [NTree.branch [leaf 1, leaf 2] [1, 1] 2, leaf 3] [2, 1] 3
    NTokens.normalize (NTokens.normalize t) = NTokens.normalize t := rfl

-- ---------------------------------------------------------------------------
-- 4. Empty / zero / unary boundary cases (rfl)
-- ---------------------------------------------------------------------------

/-- `normalize` of the empty token tree is the empty branch. -/
example : NTokens.normalize (NTokens.empty (τ := Nat)) = NTree.branch [] [] 0 := rfl

/-- `normalize` of a single-token tree is a one-child flat branch. -/
example :
    NTokens.normalize (NTokens.singleton (τ := Nat) 7) =
    NTree.branch [NTree.leaf 7] [1] 1 := rfl

/-- A unary branch normalizes to the same form as the equivalent bare leaf. -/
example :
    let t : NTokens Nat := NTree.branch [leaf 99] [1] 1
    NTokens.normalize t = t := rfl

-- ---------------------------------------------------------------------------
-- 5. normalize_wf: the canonical tree is always well-formed
-- (Bool = Bool; decide +kernel works)
-- ---------------------------------------------------------------------------

example : (NTokens.normalize (NTokens.empty (τ := Nat))).wf = true := by decide +kernel
example : (NTokens.normalize (leaf (42 : Nat))).wf = true := by decide +kernel
example :
    let t : NTokens Nat := NTree.branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3
    (NTokens.normalize t).wf = true := by decide +kernel
