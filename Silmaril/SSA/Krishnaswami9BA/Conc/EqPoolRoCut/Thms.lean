module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCut.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqPoolRoCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem PoolEqAt9BA.discard {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Lc : LTyRD16 T.parts Γ (.arr A)} {c : CTm9BA T Γ ξ (.arr A) .reg} (r : CTm9BA T Γ ξ l .reg)
    (hro : CRoReg9BA c P) (htot : CValidRegT9BA Lc c P)
    (hv : CValidReg9BA L (.slet (.lam r.wk) c) P) (hv' : CValidReg9BA L r P) :
    PoolEqAt9BA (.slet (.lam r.wk) c) r P :=
  PoolEqAt9BA.proof_discard hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  It does not need `det`: the result of a read-only first segment is fixed by
the part. -/
theorem PoolEqAt9BA.duplicate {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {c : CTm9BA T Γ ξ (.arr A) .reg} (r : CTm9BA T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg9BA c P)
    (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg9BA L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  PoolEqAt9BA.proof_duplicate hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  The two regions are read-only at the one precondition; each leaves the
part, so the second starts where the first did. -/
theorem PoolEqAt9BA.commuteRo {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
    {c₁ : CTm9BA T Γ ξ (.arr A) .reg} {c₂ : CTm9BA T Γ ξ (.arr B) .reg}
    (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg)
    (hro₁ : CRoReg9BA c₁ P) (hro₂ : CRoReg9BA c₂ P)
    (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg9BA L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P :=
  PoolEqAt9BA.proof_commuteRo hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
