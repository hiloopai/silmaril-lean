module

public import Silmaril.SSA.Krishnaswami.Run.Support.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Support

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]

/-- A permutation that fixes a tree, an action and one of its results fixes the subtree
there. -/
theorem smul_sub_of_fixes (π : FinPerm 𝔸) (t : Tree S.R X) (a : S.Act) (b : S.R a)
    (ht : π • t = t) (ha : π • a = a) (hb : (π • (b : S.Ret a.kind) : S.Ret a.kind) = b) :
    π • t.sub a b = t.sub a b :=
  proof_smul_sub_of_fixes π t a b ht ha hb

/-- A support of a node supports its action. -/
theorem supports_node_act {s : Set 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X}
    (h : Supports s (node a κ)) : Supports s a :=
  proof_supports_node_act h

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M}

/-- After a step the tree is supported by a support of the tree before and the names the step
shows.  This holds in any machine. -/
theorem StepN.supports {c c' : Tree S.R X} {w w' : W} {B N s : Finset 𝔸}
    (h : M.StepN c w B N c' w') (hs : Supports (↑s : Set 𝔸) c) :
    Supports (↑(s ∪ N) : Set 𝔸) c' :=
  StepN.proof_supports h hs

/-- After a step the tree has finite support, in any machine. -/
theorem Step.fs {c c' : Tree S.R X} {w w' : W} {B s : Finset 𝔸} (h : M.Step c w B c' w')
    (hs : Supports (↑s : Set 𝔸) c) : ∃ s' : Finset 𝔸, Supports (↑s' : Set 𝔸) c' := by
  obtain ⟨N, h⟩ := h.stepN
  exact ⟨_, h.supports hs⟩

/-- In a machine that invents no name, the names a step shows are among a support of the tree,
the names of the state before, and the names it makes private. -/
theorem StepN.names_subset (hM : M.NoInvent) {c c' : Tree S.R X} {w w' : W} {B N s : Finset 𝔸}
    (h : M.StepN c w B N c' w') (hs : Supports (↑s : Set 𝔸) c) : N ⊆ s ∪ supp w ∪ B :=
  StepN.proof_names_subset hM h hs

/-- 3.2 (a). -/
theorem Step.supports (hM : M.NoInvent) {c c' : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    (h : M.Step c w B c' w') (hs : Supports (↑s : Set 𝔸) c) :
    Supports (↑(s ∪ supp w ∪ B) : Set 𝔸) c' ∧ supp w' ⊆ s ∪ supp w ∪ B :=
  Step.proof_supports hM h hs

/-- The names of the exit of a run are among a support of the tree, the names of the first
state, and the names the run made private. -/
theorem Exits.supp_subset_union (hM : M.NoInvent) {c : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    {x : X} (h : M.Exits c w B x w') (hs : Supports (↑s : Set 𝔸) c) :
    supp (x, w') ⊆ s ∪ supp w ∪ B :=
  Exits.proof_supp_subset_union hM h hs

/-- 3.2 (b). The outcome of a run that exits has its support within a support of the tree
and the names of the state. -/
theorem Exits.supp_subset (hM : M.NoInvent) {c : Tree S.R X} {w w' : W} {B s : Finset 𝔸}
    {x : X} (h : M.Exits c w B x w') (hs : Supports (↑s : Set 𝔸) c) :
    supp (Res.mk B (x, w')) ⊆ s ∪ supp w :=
  Exits.proof_supp_subset hM h hs

end Machine

end SSA
