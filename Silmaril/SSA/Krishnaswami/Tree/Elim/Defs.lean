module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Elim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Case analysis on a tree

* `Tree.elim`: a tree is `⊥`, a leaf, or a node.  `elim_ret`, `elim_node`, `elim_bot`.
* `Tree.elimRet`: a leaf, or not.

The case analysis is classical.
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u} {α : Type*}

open Classical in
/-- Case analysis on a tree. -/
noncomputable def elim (t : Tree R X) (fr : X → α) (fn : (a : Act) → (R a → Tree R X) → α)
    (fb : α) : α :=
  if h : ∃ x, t = ret x then fr h.choose
  else if h : ∃ a, ∃ κ : R a → Tree R X, t = node a κ then fn h.choose h.choose_spec.choose
  else fb

/-- Case analysis on a tree: a leaf, or not. -/
noncomputable def elimRet (t : Tree R X) (fr : X → α) (fo : α) : α :=
  t.elim fr (fun _ _ => fo) fo

end Tree

end SSA
