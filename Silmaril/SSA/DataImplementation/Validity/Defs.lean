module

public import Silmaril.SSA.DataImplementation.Contracts.Thms
public import Silmaril.SSA.DataImplementation.Denotation.Thms

/-! # Safety on the framed inputs of the actual equation judgments -/

@[expose] public section

namespace SSA.Ref.DataImplementation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

def SafeReg (r : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ h, h ∈ P.sat γ → ∀ g w, SepAlg.Join h g w → ¬ I.M.Faults (r.den γ) w

def SafeLab (t : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop :=
  ∀ γ x h, h ∈ M.at γ x → ∀ g w, SepAlg.Join h g w → ¬ I.M.Faults (t.den γ x) w

end SSA.Ref.DataImplementation
