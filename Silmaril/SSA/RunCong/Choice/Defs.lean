module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.StepRuns.Thms

/-!
First-segment agreement with premises on runs.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' u v : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- As in Krishnaswami's `AgreeAt`, use two supported base prefixes
before one supported continuation. Test agreement when the lifted prefixes
are valid on runs for any result with an empty stop post. -/
def _root_.SSA.Designated.SC.AgreeAtRuns (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      r.den γ = Tree.bind (Tree.thrF a) k ∧ r'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a) q.1 →
        Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a') q.1 →
        I.Mt.AgreeNom D a a' q.1.1)

end Ref
end SSA.Designated
