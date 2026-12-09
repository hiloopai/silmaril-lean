module

public import Silmaril.Prelude.NTree.Defs
import Silmaril.Proofs.Prelude.NTree.Basic

/-! # Generic n-ary tree: theorems

Operations are specified by `NTree.toList leafItems`.  Every theorem here is proved in
`Silmaril.Proofs.Prelude.NTree.Basic`.
-/

@[expose] public section
namespace Silmaril.NTree

open Silmaril.Proofs.Prelude.NTree

universe u v
variable {α : Type u} {β : Type v}

/-! ## measure -/

@[simp] theorem measure_leaf_eq (leafSize : α → Nat) (p : α) :
    measure leafSize (leaf p) = leafSize p := rfl

@[simp] theorem measureList_nil_eq (leafSize : α → Nat) :
    measureList leafSize [] = 0 := rfl

@[simp] theorem measureList_cons_eq (leafSize : α → Nat) (c : NTree α) (cs : List (NTree α)) :
    measureList leafSize (c :: cs) = measure leafSize c + measureList leafSize cs := rfl

@[simp] theorem measure_branch_eq (leafSize : α → Nat) (cs : List (NTree α)) (csz : List Nat)
    (tot : Nat) :
    measure leafSize (branch cs csz tot) = measureList leafSize cs := rfl

/-! ## wf -/

@[simp] theorem wf_leaf_eq (leafSize : α → Nat) (p : α) :
    wf leafSize (leaf p) = true := rfl

/-- A branch is well-formed iff `cs.length = csz.length`, `csz.sum = tot`, and all children
    satisfy the per-child cache condition. -/
theorem wf_branch (leafSize : α → Nat) (cs : List (NTree α)) (csz : List Nat) (tot : Nat) :
    wf leafSize (branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧ wfChildren leafSize cs csz = true :=
  Proofs.Prelude.NTree.wf_branch_iff

/-- `wfChildren` holds for empty lists. -/
@[simp] theorem wfChildren_nil_eq (leafSize : α → Nat) :
    wfChildren leafSize [] [] = true := rfl

/-- `wfChildren` on a cons pair holds iff the head is well-formed, the cached size matches
    the actual measure, and the tail is well-formed. -/
theorem wfChildren_cons (leafSize : α → Nat) (c : NTree α) (cs : List (NTree α))
    (s : Nat) (ss : List Nat) :
    wfChildren leafSize (c :: cs) (s :: ss) = true ↔
    wf leafSize c = true ∧ s = measure leafSize c ∧ wfChildren leafSize cs ss = true :=
  Proofs.Prelude.NTree.wfChildren_cons_iff

/-- `wfChildren` implies equal lengths. -/
theorem wfChildren_length_eq {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) : cs.length = csz.length :=
  Proofs.Prelude.NTree.wfChildren_length h

/-- For well-formed children lists, `measureList leafSize cs = csz.sum`. -/
theorem wfChildren_measureList_eq {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) :
    measureList leafSize cs = csz.sum :=
  Proofs.Prelude.NTree.wfChildren_measureList_eq h

/-- For well-formed children lists, each child's cached size equals its measure. -/
theorem wfChildren_get_eq {leafSize : α → Nat} {cs : List (NTree α)} {csz : List Nat}
    (h : wfChildren leafSize cs csz = true) (i : Fin cs.length) :
    wf leafSize (cs.get i) = true ∧
    csz.get ⟨i.val, wfChildren_length_eq h ▸ i.isLt⟩ =
      measure leafSize (cs.get i) :=
  Proofs.Prelude.NTree.wfChildren_get h i

/-! ## toList -/

@[simp] theorem toList_leaf_eq (leafItems : α → List β) (p : α) :
    toList leafItems (leaf p) = leafItems p := rfl

@[simp] theorem toListChildren_nil_eq (leafItems : α → List β) :
    toListChildren leafItems [] = [] := rfl

@[simp] theorem toListChildren_cons_eq (leafItems : α → List β) (c : NTree α)
    (cs : List (NTree α)) :
    toListChildren leafItems (c :: cs) =
      toList leafItems c ++ toListChildren leafItems cs := rfl

@[simp] theorem toList_branch_eq (leafItems : α → List β) (cs : List (NTree α))
    (csz : List Nat) (tot : Nat) :
    toList leafItems (branch cs csz tot) = toListChildren leafItems cs := rfl

/-- For well-formed trees, `(toList leafItems t).length = measure leafSize t`. -/
theorem toList_length_eq {leafSize : α → Nat} {leafItems : α → List β}
    (hsize : ∀ p, (leafItems p).length = leafSize p) {t : NTree α}
    (hwf : wf leafSize t = true) :
    (toList leafItems t).length = measure leafSize t :=
  Proofs.Prelude.NTree.toList_length_eq_measure hsize hwf

/-! ## findChild -/

/-- `findChild (s :: ss) k = some (0, k)` when `k < s`. -/
theorem findChild_lt (s : Nat) (ss : List Nat) {k : Nat} (hk : k < s) :
    findChild (s :: ss) k = some (0, k) :=
  Proofs.Prelude.NTree.findChild_cons_lt ss hk

/-- `findChild (s :: ss) k = (findChild ss (k - s)).map (↑·, id)` when `k ≥ s`. -/
theorem findChild_ge (s : Nat) (ss : List Nat) {k : Nat} (hk : ¬ k < s) :
    findChild (s :: ss) k =
    (findChild ss (k - s)).map (fun p => (p.1 + 1, p.2)) :=
  Proofs.Prelude.NTree.findChild_cons_ge ss hk

/-- If `findChild` returns `some (i, lk)` then `i < csz.length`. -/
theorem findChild_lt_len {csz : List Nat} {k i lk : Nat}
    (h : findChild csz k = some (i, lk)) : i < csz.length :=
  Proofs.Prelude.NTree.findChild_lt_length h

/-- If `findChild` returns `some (i, lk)` then `lk < csz[i]`. -/
theorem findChild_lk_lt {csz : List Nat} {k i lk : Nat}
    (h : findChild csz k = some (i, lk)) : lk < csz.getD i 0 :=
  Proofs.Prelude.NTree.findChild_lk_lt_size h

/-- `findChild csz k = none` iff `k ≥ csz.sum`. -/
theorem findChild_none {csz : List Nat} {k : Nat} :
    findChild csz k = none ↔ csz.sum ≤ k :=
  Proofs.Prelude.NTree.findChild_none_iff

/-! ## get? specification -/

/-- **Routing is correct**: `get? leafGet t k = (toList leafItems t)[k]?` for well-formed `t`,
    given `leafGet k p = (leafItems p)[k]?`.  Routing uses cached offsets; no flattening. -/
theorem get?_spec {leafSize : α → Nat} {leafItems : α → List β}
    (hsize : ∀ p, (leafItems p).length = leafSize p)
    {leafGet : Nat → α → Option β}
    (hget : ∀ k p, leafGet k p = (leafItems p)[k]?)
    {t : NTree α} (hwf : wf leafSize t = true) (k : Nat) :
    get? leafGet t k = (toList leafItems t)[k]? :=
  Proofs.Prelude.NTree.get?_eq hsize hget hwf k

end Silmaril.NTree
