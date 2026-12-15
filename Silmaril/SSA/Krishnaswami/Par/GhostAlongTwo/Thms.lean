module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongNew.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongTwo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongTwo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two steps against one, along frames (notes/concurrent/theorems.md (A5))

For the heap rules of `equations.md` 4.7 and 4.8 in which two actions are one: `write-write`,
`write-free`, `alloc-write`, `alloc-new`.  The environment may move between the two steps and
cannot move inside the one, so the two halves are proved in different ways.

* `refNom_two_one`: two steps refine one.  The one step is done where the first of the two is.
  The part after it is asked to have the room of the part after the first of the two, beside
  the frames that do not have the names of the step; so the moves between the two steps are
  moves beside it.  The second of the two steps is asked to make no name and to come to the
  same part.
* `refNom_one_two`: one step is refined by two.  Both are done in the frame of the one.
* `refNom_op_stay`: a step that makes no name and leaves the part as it is refines what its
  continuation refines.  With no step at all beside a frame, the tree refines every tree: it
  shows only what the environment shows alone.
* `only_localAct_of`: an action that is local in `M` is local in `M.only 𝒜`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- An action of `𝒜` that is local in `M` is local in `M.only 𝒜`. -/
theorem only_localAct_of {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) (h : M.LocalAct a) :
    (M.only 𝒜).LocalAct a :=
  proof_only_localAct_of ha h

variable {a a' : S.Act} {b : S.R a → S.Act} {k : (x : S.R a) → S.R (b x) → Tree S.R X}
  {k' : S.R a' → Tree S.R X} {s : Finset 𝔸} {h : W}

/-- Two steps refine one, done where the first of the two is. -/
theorem refNom_two_one (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hsa' : supp a' ⊆ s)
    (hh : supp h ⊆ s) (hk' : FunSupports (↑s : Set 𝔸) k')
    (H : ∀ g w B x w' h₁, Disjoint B s → Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h₁ g w' → ∃ x' w'' h₁', M.Step (Tree.op a') w B (Tree.ret x') w'' ∧ Join h₁' g w'' ∧
        (∀ g', Disjoint B (supp g') → (∃ v, Join h₁ g' v) → ∃ v, Join h₁' g' v) ∧
        ∀ g₁ w₁ B₂ y w₁' h₂, Join h₁ g₁ w₁ → M.Step (Tree.op (b x)) w₁ B₂ (Tree.ret y) w₁' →
          Join h₂ g₁ w₁' → B₂ = ∅ ∧ h₂ = h₁' ∧ k x y = k' x') :
    M.RefNom s (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op (b x)) (k x))
      (Tree.bind (Tree.op a') k') h :=
  proof_refNom_two_one hI hW hsa' hh hk' H

/-- One step is refined by two, both done in the frame of the one. -/
theorem refNom_one_two
    (hK : FunSupports (↑s : Set 𝔸) fun x => Tree.bind (Tree.op (b x)) (k x))
    (hk : ∀ x, ∃ sd : Finset 𝔸, FunSupports (↑sd : Set 𝔸) (k x))
    (H : ∀ g w B x' w'' h₁', Disjoint B s → Join h g w →
      M.Step (Tree.op a') w B (Tree.ret x') w'' → Join h₁' g w'' →
        ∃ x w' h₁ y, M.Step (Tree.op a) w B (Tree.ret x) w' ∧ Join h₁ g w' ∧
          M.Step (Tree.op (b x)) w' ∅ (Tree.ret y) w'' ∧ k x y = k' x') :
    M.RefNom s (Tree.bind (Tree.op a') k')
      (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op (b x)) (k x)) h :=
  proof_refNom_one_two hK hk H

/-- A step that makes no name and leaves the part as it is refines what its continuation
refines. -/
theorem refNom_op_stay {a : S.Act} {k : S.R a → Tree S.R X} {c' : Tree S.R X}
    (hsa : supp a ⊆ s) (hh : supp h ⊆ s)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      B = ∅ ∧ h' = h ∧ M.RefNom s (k x) c' h) :
    M.RefNom s (Tree.bind (Tree.op a) k) c' h :=
  proof_refNom_op_stay hsa hh H

end Machine

end SSA
