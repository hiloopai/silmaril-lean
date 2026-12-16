module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqAt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqAt.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}

include hE hI hW1

/-- **The bridge, for equality at a type.**  Two valid regions whose trees are two trees of the
model before one continuation are equal at the type, at each part of the precondition, if the
two trees of the model agree along frames at the state of the part. -/
theorem AgreeAtD16.teqAt {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : AgreeAtD16 s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : TEqAtD16 L s s' P :=
  AgreeAtD16.proof_teqAt hE hI hW1 h hv hv'

/-! ## The laws by an effect -/

variable (hL : ∀ a, I.mach.LocalAct a)

include hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem teqAt_discardD16 {A : S.Ty} {P : CAssnD16 T Γ} {Lc : LTyRD16 T.parts Γ (.arr A)}
    {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T Γ l .reg) (hro : CRoRegD16 c P)
    (htot : CValidRegTD16 Lc c P)
    (hv : CValidRegD16 L (.slet (.lam r.wk) c) P) (hv' : CValidRegD16 L r P) :
    TEqAtD16 L (.slet (.lam r.wk) c) r P :=
  proof_teqAt_discardD16 hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  A read-only region run twice is the region run once, with its result used
twice. -/
theorem teqAt_duplicateD16 {A : S.Ty} {P : CAssnD16 T Γ} {c : CTmD16 T Γ (.arr A) .reg}
    (r : CTmD16 T (A :: A :: Γ) l .reg) (hro : CRoRegD16 c P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidRegD16 L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    TEqAtD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  proof_teqAt_duplicateD16 hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  Two read-only regions, typed at the one precondition, in either order. -/
theorem teqAt_commuteRoD16 {A B : S.Ty} {P : CAssnD16 T Γ} {c₁ : CTmD16 T Γ (.arr A) .reg}
    {c₂ : CTmD16 T Γ (.arr B) .reg} (r : CTmD16 T (B :: A :: Γ) l .reg) (hro₁ : CRoRegD16 c₁ P)
    (hro₂ : CRoRegD16 c₂ P) (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidRegD16 L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    TEqAtD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  proof_teqAt_commuteRoD16 hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
