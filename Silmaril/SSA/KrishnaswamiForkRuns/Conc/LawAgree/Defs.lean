module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

variable (M) in
/-- **The tree `c` faults at once from `w`**: it is at an action whose step from `w` is a fault.
It is `Faults` for the run of no step. -/
def FaultsNow (c : Tree S.R X) (w : W) : Prop :=
  ∃ (a : S.Act) (κ : S.R a → Tree S.R X), c = Tree.node a κ ∧ M.step a w = none

end SSA.Machine

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Ref (TyDen actSigOf)
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **`AgreeAt`, with the premise that validity on runs gives.**  The trees of the two regions are
two trees of the model before one continuation, at each part of `P`, knowing the names of the
environment and of the part, or more; the names known support the two trees and the continuation;
and the two trees agree along frames at the state of the part, if neither faults at once from the
state of the part alone. -/
def _root_.SSA.SC.AgreeAtRuns (s s' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (¬ I.Mt.FaultsNow a q.1.1 → ¬ I.Mt.FaultsNow a' q.1.1 → I.Mt.AgreeNom D a a' q.1.1)

end SSA.V4b3f8f5b.Ref
