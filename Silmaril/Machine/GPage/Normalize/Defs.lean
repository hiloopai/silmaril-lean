module

public import Silmaril.Machine.GPage.Defs

/-! # Generic normalisation for `GPage`

`GPage.normalize [DecidableEq α]` produces the **canonical compressed form**
of any page. It traverses the tree bottom-up and collapses a `branch` node
whose two normalised children are identical `uniform` values.

## Relation to `mkBranch`

`mkBranch [BEq α]` is the update-time smart constructor that collapses
equal uniform halves using `BEq`. `normalize [DecidableEq α]` is an
explicit full-traversal compressor that uses propositional equality:
- it needs no `LawfulBEq` assumption;
- it is idempotent;
- it is a canonical representative of the extensional equivalence class.

## Normal form

A page `p` is in *normal form* if `normalize p = p`. Every `branch l r`
in normal form has at least one non-`uniform` child, or the two uniform
values differ.

## Properties (see `Silmaril.Machine.GPage.Normalize.Thms`)

- **Read coherence**: `(normalize p).read i = p.read i`
- **Idempotence**: `normalize (normalize p) = normalize p`
- **Uniform iff**: `normalize p = uniform a ↔ ∀ i < 2^h, p.read i = a`
- **Extensional quotient**: `normalize p = normalize q ↔ ∀ i < 2^h, p.read i = q.read i`

## Space cost

A `uniform` page normalises to itself in O(h) time (the traversal still
visits each level once), producing 1 node. A sparse page with `k` distinct
leaf values produces at most `2*k - 1` nodes. The uniform case is free at
read time (O(1)); `normalize` is called explicitly only when a canonical
tree form is needed (e.g. hashing, structural comparison).

## What expands data

`update` with `mkBranch` normalises only the write path; `normalize`
cleans up siblings. After `n` writes to an initially uniform tree, calling
`normalize` can reduce the node count from O(n·h) back to O(2^h) in the
worst case — but `normalize` itself takes O(nodeCount p) time.
-/

@[expose] public section

namespace Silmaril.Machine

universe u

variable {α : Type u}

/-! ## Normalisation -/

/-- Compress a `GPage` to its canonical form.
Traverses the tree bottom-up, recursively normalising each subtree, then
collapsing a `branch` whose two normalised children are identical `uniform`
nodes. Uses propositional equality from `DecidableEq`; no `LawfulBEq`
assumption needed. -/
def GPage.normalize [DecidableEq α] : {h : Nat} → GPage α h → GPage α h
  | _, .uniform a => .uniform a
  | _, .branch l r =>
    let l' := GPage.normalize l
    let r' := GPage.normalize r
    match l', r' with
    | .uniform a, .uniform b => if h : a = b then .uniform a else .branch l' r'
    | _, _ => .branch l' r'

/-! ## Examples (kernel-verified) -/

section NormalizeExamples

/-- A uniform page normalises to itself. -/
example : GPage.normalize (GPage.uniform (0 : UInt8) : GPage UInt8 4) =
    GPage.uniform 0 := rfl

/-- Write to a slot then write it back: normalize recovers the uniform page. -/
example :
    GPage.normalize
      ((GPage.uniform (0 : UInt8) : GPage UInt8 4)
        |>.updateFin ⟨3, by norm_num⟩ 7
        |>.updateFin ⟨3, by norm_num⟩ 0) =
    GPage.uniform 0 := by decide +kernel

/-- A page with two distinct values stays a branch after normalization. -/
example :
    GPage.normalize
      ((GPage.uniform (0 : UInt8) : GPage UInt8 1).updateFin ⟨0, by norm_num⟩ 1) ≠
    GPage.uniform 1 := by decide +kernel

/-- Normalising twice gives the same result as normalising once. -/
example :
    let p : GPage UInt8 2 :=
      (GPage.uniform (0 : UInt8) : GPage UInt8 2).updateFin ⟨0, by norm_num⟩ 1
    GPage.normalize (GPage.normalize p) = GPage.normalize p := by decide +kernel

/-- A `UInt16` page normalises correctly. -/
example :
    GPage.normalize
      ((GPage.uniform (0 : UInt16) : GPage UInt16 4)
        |>.updateFin ⟨5, by norm_num⟩ 100
        |>.updateFin ⟨5, by norm_num⟩ 0) =
    GPage.uniform 0 := by decide +kernel

end NormalizeExamples

end Silmaril.Machine
