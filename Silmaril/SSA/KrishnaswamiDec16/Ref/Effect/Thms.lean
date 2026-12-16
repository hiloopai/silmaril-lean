module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Effect.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Effect

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Effect.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- discard -/
theorem AgreeRegD16.discard {A : S.Ty} {P : AssnD16 I Γ} {K : LTyRD16 I Γ (.arr A)}
    {c : RTmD16 I Γ (.arr A) .reg} {ε : Fx} (hc : ValidRegD16 .tot K c P ε) (hro : ε.ro)
    (r : RTmD16 I Γ l .reg) : AgreeRegD16 (.slet (.lam r.wk) c) r P :=
  AgreeRegD16.proof_discard hE hI hW1 hc hro r

/-- duplicate -/
theorem AgreeRegD16.duplicate {A : S.Ty} {P : AssnD16 I Γ} {K : LTyRD16 I Γ (.arr A)}
    {c : RTmD16 I Γ (.arr A) .reg} {ε : Fx} (hc : ValidRegD16 .part K c P ε) (hro : ε.ro)
    (r : RTmD16 I (A :: A :: Γ) l .reg) :
    AgreeRegD16 (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  AgreeRegD16.proof_duplicate hE hI hW1 hc hro r

/-- commute-ro -/
theorem AgreeRegD16.commuteRo {A B : S.Ty} {P : AssnD16 I Γ} {K₁ : LTyRD16 I Γ (.arr A)}
    {K₂ : LTyRD16 I Γ (.arr B)} {c₁ : RTmD16 I Γ (.arr A) .reg} {c₂ : RTmD16 I Γ (.arr B) .reg}
    {ε₁ ε₂ : Fx} (h₁ : ValidRegD16 .part K₁ c₁ P ε₁) (hro₁ : ε₁.ro)
    (h₂ : ValidRegD16 .part K₂ c₂ P ε₂) (hro₂ : ε₂.ro) (r : RTmD16 I (B :: A :: Γ) l .reg) :
    AgreeRegD16 (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  AgreeRegD16.proof_commuteRo hE hI hW1 h₁ hro₁ h₂ hro₂ r

/-- det: a refinement of a deterministic region by one that cannot block is an equation. -/
theorem AgreeRegD16.det {L : LTyRD16 I Γ l} {P : AssnD16 I Γ} {r r' : RTmD16 I Γ l .reg} {ε ε' : Fx}
    (hr : ValidRegD16 .part L r P ε) (hnb : ε.nb) (hr' : ValidRegD16 .part L r' P ε') (hdet : ε'.det)
    (href : AgreeRegD16 (RTmD16.choice r r') r' P) : AgreeRegD16 r r' P :=
  AgreeRegD16.proof_det hE hI hW1 hr hnb hr' hdet href

end

end Ref

end SSA
