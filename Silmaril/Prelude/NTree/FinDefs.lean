module

public import Silmaril.Prelude.NTree.Defs

/-! # Genuine Fin-backed n-ary tree (`Silmaril.NTreeFin`)

`NTreeFin α` is an n-ary tree whose branch stores children as a **genuine**
`Fin n → NTreeFin α` function rather than a `List`.  This representation makes the arity
explicit in the type and avoids the indirection of converting through `List.ofFn`.

## Relationship to `NTree`

`NTreeFin` and `NTree` are dual representations of the same abstract structure:
* `NTreeFin.toNTree : NTreeFin α → NTree α` converts to the list-backed representation.
* `toNTree_branch_eq` states the conversion formula (`rfl` proof).
* `toNTree_children_ordered` states that child `i` is preserved in order.
* `NTreeFin.wf` mirrors `NTree.wf` through the conversion.

The list-backed `NTree` is preferred for proofs (structural recursion on `List` is natural
in Lean 4) and runtime performance.  `NTreeFin` is the **semantic source of truth** for the
genuine Fin-indexed branch constructor.

## Stability note
`NTreeFin` is a **provisional** addition alongside the list-backed `NTree` layer.
Full bidirectional conversion (`NTree → NTreeFin`) is left as future work.
-/

@[expose] public section
namespace Silmaril

universe u

/-- A genuine Fin-backed n-ary tree.  `branch n child sizes total` has arity `n`;
    `child : Fin n → NTreeFin α` stores children directly as a function;
    `sizes : Fin n → Nat` caches each child's size; `total : Nat` caches the sum.

    Compare with `NTree.branch`: the list-backed `NTree` stores children as `List (NTree α)`,
    which is better for structural recursion.  `NTreeFin` is the genuine Fin-indexed form;
    use `NTreeFin.toNTree` to obtain the list-backed version. -/
inductive NTreeFin (α : Type u) : Type u where
  /-- A single payload.  Leaves are single payloads. -/
  | leaf (payload : α)
  /-- An n-ary branch with genuine `Fin n →` children and cached sizes.
      Arity zero is an empty branch; arity one is unary. -/
  | branch (n : Nat) (child : Fin n → NTreeFin α) (sizes : Fin n → Nat) (total : Nat)

namespace NTreeFin

variable {α : Type u}

/-! ## Conversion to the list-backed `NTree` -/

/-- Convert to the list-backed representation by applying `List.ofFn`.
    Structural termination holds because `child i` is a syntactic subterm of
    `branch n child sizes total` for each `i : Fin n`. -/
def toNTree : NTreeFin α → NTree α
  | leaf p => NTree.leaf p
  | branch _ child sizes total =>
      NTree.branch
        (List.ofFn (fun i => (child i).toNTree))
        (List.ofFn sizes)
        total

/-! ## Conversion laws (all by `rfl` or by `simp [List.getElem_ofFn]`) -/

/-- The converted branch formula.  The `cs`, `csz`, and `tot` fields are exactly
    `List.ofFn` applications. -/
theorem toNTree_branch_eq (n : Nat) (child : Fin n → NTreeFin α)
    (sizes : Fin n → Nat) (total : Nat) :
    (NTreeFin.branch n child sizes total).toNTree =
      NTree.branch
        (List.ofFn (fun i => (child i).toNTree))
        (List.ofFn sizes)
        total := rfl

/-- The arity (child count) is preserved by conversion. -/
theorem toNTree_arity (n : Nat) (child : Fin n → NTreeFin α)
    (sizes : Fin n → Nat) (total : Nat) :
    (NTreeFin.branch n child sizes total).toNTree.arity = n := by
  simp [toNTree, NTree.arity, List.length_ofFn]

/-- Child `i` of the converted branch is the conversion of `child i`.
    Stated as an equality on the `List.get` accessor. -/
theorem toNTree_children_ordered (n : Nat) (child : Fin n → NTreeFin α)
    (_sizes : Fin n → Nat) (_total : Nat) (i : Fin n) :
    (List.ofFn (fun j => (child j).toNTree)).get
        ⟨i.val, by simp [List.length_ofFn]⟩
    = (child i).toNTree := by
  simp [List.getElem_ofFn]

/-- The cached size list of the converted branch is `List.ofFn sizes`.
    Follows immediately from `toNTree_branch_eq`. -/
theorem toNTree_sizes_eq (n : Nat) (child : Fin n → NTreeFin α)
    (sizes : Fin n → Nat) (total : Nat) :
    (NTreeFin.branch n child sizes total).toNTree =
      NTree.branch (List.ofFn (fun i => (child i).toNTree)) (List.ofFn sizes) total := rfl

/-! ## Well-formedness bridge -/

/-- `NTreeFin.wf leafSize t = true` iff cached sizes agree with the actual measure.
    Defined in terms of `NTree.wf` through the conversion. -/
def wf (leafSize : α → Nat) (t : NTreeFin α) : Bool :=
  t.toNTree.wf leafSize

/-- A leaf is always well-formed (immediate from the definition). -/
@[simp] theorem wf_leaf (leafSize : α → Nat) (p : α) :
    NTreeFin.wf leafSize (NTreeFin.leaf p) = true := rfl

/-- A branch is well-formed iff `NTree.wf` holds on the converted tree. -/
theorem wf_branch_iff_toNTree (leafSize : α → Nat) (n : Nat)
    (child : Fin n → NTreeFin α) (sizes : Fin n → Nat) (total : Nat) :
    NTreeFin.wf leafSize (NTreeFin.branch n child sizes total) = true ↔
    NTree.wf leafSize ((NTreeFin.branch n child sizes total).toNTree) = true := by
  simp [NTreeFin.wf]

end NTreeFin

end Silmaril
