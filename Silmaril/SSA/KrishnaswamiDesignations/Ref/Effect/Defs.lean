module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Effect.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.GhostComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Effect.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l : S.LTy}

/-- The choice between two regions, by a ghost: `let b = inhale (b : 1 + 1. emp); case b {…}`. -/
abbrev RTm.choice (r r' : RTm I♭ Γ l .reg) : RTm I♭ Γ l .reg :=
  .inhale (.sum .unit .unit) Assn.emp (.case (.var .z) r.wk.wk r'.wk.wk)

theorem RTm.den_case_of_inl {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)} {γ : I.env Γ}
    {a : I.ty A} (hv : I.val v γ = Sum.inl a) (r₁ : RTm I♭ (A :: Γ) l .reg)
    (r₂ : RTm I♭ (B :: Γ) l .reg) : (RTm.case v r₁ r₂).den γ = r₁.den (γ, a) := by
  simp only [RTm.den, hv]

end Ref

end SSA.Designated
