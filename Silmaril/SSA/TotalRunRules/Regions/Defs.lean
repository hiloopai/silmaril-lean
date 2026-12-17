module

public import Silmaril.SSA.TotalRunRules.Progress.Defs
public import Silmaril.SSA.RunEffectRules.Derivation.Defs

/-! Quiet progress at typed region entries of Neel Krishnaswami's SSA. -/

@[expose] public section

namespace SSA.TotalRunRules

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r d : CTm T Γ ξ l .reg}

/-- Test only the supported entries of the precondition. -/
def RegQuiet (s : CTm T Γ ξ l .reg) (F : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ F.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    Quiet I.Mt T.sem D (s.den γ) q.1

end SSA.TotalRunRules
