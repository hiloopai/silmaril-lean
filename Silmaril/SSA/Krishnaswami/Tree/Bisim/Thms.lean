module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Bisim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Bisim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two trees that a bisimulation relates are equal

A tree is a labelling of paths, so two trees are equal if they have the same label at every
path.  `Tree.eq_of_bisim` puts this as a proof principle: a relation on trees, any two trees
of which are equal, or are both `⊥`, or are the same leaf, or are nodes of the same action
whose subtrees are related again, relates only equal trees.

It is used for equations between trees that loops make, where the unfolding of a loop does
not end (`Par/ChRace.lean`).
-/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u}

/-- Two trees that a bisimulation relates are equal. -/
theorem eq_of_bisim (B : Tree R X → Tree R X → Prop)
    (hB : ∀ t t', B t t' → t = t' ∨ (t = ⊥ ∧ t' = ⊥) ∨ (∃ x, t = ret x ∧ t' = ret x) ∨
      ∃ (a : Act) (κ κ' : R a → Tree R X), t = node a κ ∧ t' = node a κ' ∧ ∀ b, B (κ b) (κ' b))
    {t t' : Tree R X} (h : B t t') : t = t' :=
  proof_eq_of_bisim B hB h

end Tree

end SSA
