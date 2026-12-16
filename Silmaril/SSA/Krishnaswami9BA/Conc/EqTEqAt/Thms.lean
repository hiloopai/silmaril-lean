module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqAt.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqAt.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}

include hE hI hW1

/-- **The bridge, for equality at a type.**  Two valid regions whose trees are two trees of the
model before one continuation are equal at the type, at each part of the precondition, if the
two trees of the model agree along frames at the state of the part. -/
theorem AgreeAt9BA.teqAt {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : AgreeAt9BA s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : TEqAt9BA L s s' P :=
  AgreeAt9BA.proof_teqAt hE hI hW1 h hv hv'

/-! ## The laws by an effect -/

variable (hL : ∀ a, I.mach.LocalAct a)

include hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem teqAt_discard9BA {A : S.Ty} {P : CAssnD16 T Γ} {Lc : LTyRD16 T.parts Γ (.arr A)}
    {c : CTm9BA T Γ ξ (.arr A) .reg} (r : CTm9BA T Γ ξ l .reg) (hro : CRoReg9BA c P)
    (htot : CValidRegT9BA Lc c P)
    (hv : CValidReg9BA L (.slet (.lam r.wk) c) P) (hv' : CValidReg9BA L r P) :
    TEqAt9BA L (.slet (.lam r.wk) c) r P :=
  proof_teqAt_discard9BA hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  A read-only region run twice is the region run once, with its result used
twice. -/
theorem teqAt_duplicate9BA {A : S.Ty} {P : CAssnD16 T Γ} {c : CTm9BA T Γ ξ (.arr A) .reg}
    (r : CTm9BA T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg9BA c P)
    (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg9BA L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    TEqAt9BA L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  proof_teqAt_duplicate9BA hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  Two read-only regions, typed at the one precondition, in either order. -/
theorem teqAt_commuteRo9BA {A B : S.Ty} {P : CAssnD16 T Γ} {c₁ : CTm9BA T Γ ξ (.arr A) .reg}
    {c₂ : CTm9BA T Γ ξ (.arr B) .reg} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg) (hro₁ : CRoReg9BA c₁ P)
    (hro₂ : CRoReg9BA c₂ P) (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg9BA L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    TEqAt9BA L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P :=
  proof_teqAt_commuteRo9BA hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
