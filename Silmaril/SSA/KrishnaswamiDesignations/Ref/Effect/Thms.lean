module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Effect.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Effect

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

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- discard -/
theorem AgreeReg.discard {A : S.Ty} {P : Assn I♭ Γ} {K : LTyR I♭ Γ (.arr A)}
    {c : RTm I♭ Γ (.arr A) .reg} {ε : Fx} (hc : ValidReg .tot K c P ε) (hro : ε.ro)
    (r : RTm I♭ Γ l .reg) : AgreeReg (.slet (.lam r.wk) c) r P :=
  AgreeReg.proof_discard hE hI hW1 hc hro r

/-- duplicate -/
theorem AgreeReg.duplicate {A : S.Ty} {P : Assn I♭ Γ} {K : LTyR I♭ Γ (.arr A)}
    {c : RTm I♭ Γ (.arr A) .reg} {ε : Fx} (hc : ValidReg .part K c P ε) (hro : ε.ro)
    (r : RTm I♭ (A :: A :: Γ) l .reg) :
    AgreeReg (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  AgreeReg.proof_duplicate hE hI hW1 hc hro r

/-- commute-ro -/
theorem AgreeReg.commuteRo {A B : S.Ty} {P : Assn I♭ Γ} {K₁ : LTyR I♭ Γ (.arr A)}
    {K₂ : LTyR I♭ Γ (.arr B)} {c₁ : RTm I♭ Γ (.arr A) .reg} {c₂ : RTm I♭ Γ (.arr B) .reg}
    {ε₁ ε₂ : Fx} (h₁ : ValidReg .part K₁ c₁ P ε₁) (hro₁ : ε₁.ro)
    (h₂ : ValidReg .part K₂ c₂ P ε₂) (hro₂ : ε₂.ro) (r : RTm I♭ (B :: A :: Γ) l .reg) :
    AgreeReg (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  AgreeReg.proof_commuteRo hE hI hW1 h₁ hro₁ h₂ hro₂ r

/-- det: a refinement of a deterministic region by one that cannot block is an equation. -/
theorem AgreeReg.det {L : LTyR I♭ Γ l} {P : Assn I♭ Γ} {r r' : RTm I♭ Γ l .reg} {ε ε' : Fx}
    (hr : ValidReg .part L r P ε) (hnb : ε.nb) (hr' : ValidReg .part L r' P ε') (hdet : ε'.det)
    (href : AgreeReg (RTm.choice r r') r' P) : AgreeReg r r' P :=
  AgreeReg.proof_det hE hI hW1 hr hnb hr' hdet href

end

end Ref

end SSA.Designated
