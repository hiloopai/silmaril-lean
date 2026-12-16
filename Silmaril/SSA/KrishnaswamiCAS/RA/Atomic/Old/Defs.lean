module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Old.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The actions of step 1 in the stage (notes/concurrent/ra/cas.md 5.3, (TR2))

RA-safety of the stage (`ASafe`, `RA/Atomic/Clauses.lean`) gives a node of a kind of step 1 the
clauses of step 1.  The machine of the stage steps at such a kind as the machine of step 1
(`step_inl`), beside the cells, which no step reads.  So what step 1 knows of an action holds in
the stage.

* `aSafe_old_base`: a node of an action of step 1 is RA-safe in the stage if the action does not
  fault on the machine of step 1 from the memory of the part beside any frame, and each step leaves
  the frame and goes on safely.  The cells and the tokens of the part are as they were.
* `aSafe_old_of_rSafeD`: so it is, if the one action is RA-safe in step 1 from the memory of the
  part, and the stage goes on safely from each exit of it.  The cells of the part are a frame.
* `ATriple.read`, `ATriple.write`, `ATriple.alloc`, `ATriple.free`: the triples of the four heap
  actions, for `l ↦ v` read in RA (`ptsTo`).
* `AtRoot`, `NoAt`: a tree with a node of an atomic kind at its root; a tree with no node of an
  atomic kind, hereditarily.  `noAt_ret`, `noAt_bot`, `noAt_node`, `noAt_old`, `noAt_thr`,
  `NoAt.bind`.
* `RSafeDF.sub_map`: one unfolding of step 1 asks its relation at the subtrees of the root only.
* `aSafe_iff_of_noAt`: **(TR2)**: for a tree with no atomic node, RA-safety with the four clauses
  is RA-safety of step 1, on the machine beside the cells.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

/-! ## Trees with no atomic node -/

section NoAtDef

variable {𝔸 : Type} {Fml X : Type}

/-- The tree is a node of one of the four atomic kinds. -/
def AtRoot (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) : Prop :=
  ∃ (k : Op) (v : (asig 𝔸).Arg (.inr k)) (κ : _ → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X),
    c = Tree.node (⟨.inl (.inr k), v⟩ : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ

/-- No node of an atomic kind occurs in the tree: the greatest predicate that excludes one at the
root and holds of the subtrees. -/
def NoAt (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) : Prop :=
  ∃ P : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X → Prop, P c ∧
    ∀ t, P t → ¬ AtRoot t ∧ ∀ (a : (thrSigF 𝔸 Fml (asig 𝔸)).Act) κ, t = Tree.node a κ →
      ∀ r, P (κ r)

end NoAtDef

end Atomic

end RAV

end SSA
