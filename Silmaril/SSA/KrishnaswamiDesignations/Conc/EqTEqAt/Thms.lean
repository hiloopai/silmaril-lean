module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqAt.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}

include hE hI hW1

/-- **The bridge, for equality at a type.**  Two valid regions whose trees are two trees of the
model before one continuation are equal at the type, at each part of the precondition, if the
two trees of the model agree along frames at the state of the part. -/
theorem _root_.SSA.Designated.SC.AgreeAt.teqAt {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAt s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P :=
  _root_.SSA.Designated.SC.AgreeAt.proof_teqAt hE hI hW1 h hv hv'

/-! ## The laws by an effect -/

variable (hL : ∀ a, I.mach.LocalAct a)

include hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem teqAt_discard {A : S.Ty} {P : CAssn T Γ} {Lc : LTyR T.parts Γ (.arr A)}
    {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T Γ ξ l .reg) (hro : CRoReg c P)
    (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    TEqAt L (.slet (.lam r.wk) c) r P :=
  proof_teqAt_discard hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  A read-only region run twice is the region run once, with its result used
twice. -/
theorem teqAt_duplicate {A : S.Ty} {P : CAssn T Γ} {c : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    TEqAt L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  proof_teqAt_duplicate hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  Two read-only regions, typed at the one precondition, in either order. -/
theorem teqAt_commuteRo {A B : S.Ty} {P : CAssn T Γ} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (hro₁ : CRoReg c₁ P)
    (hro₂ : CRoReg c₂ P) (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    TEqAt L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P :=
  proof_teqAt_commuteRo hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA.Designated
