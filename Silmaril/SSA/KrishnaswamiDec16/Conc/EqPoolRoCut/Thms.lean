module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem PoolEqAtD16.discard {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Lc : LTyRD16 T.parts Γ (.arr A)} {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T Γ l .reg)
    (hro : CRoRegD16 c P) (htot : CValidRegTD16 Lc c P)
    (hv : CValidRegD16 L (.slet (.lam r.wk) c) P) (hv' : CValidRegD16 L r P) :
    PoolEqAtD16 (.slet (.lam r.wk) c) r P :=
  PoolEqAtD16.proof_discard hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  It does not need `det`: the result of a read-only first segment is fixed by
the part. -/
theorem PoolEqAtD16.duplicate {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T (A :: A :: Γ) l .reg) (hro : CRoRegD16 c P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidRegD16 L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  PoolEqAtD16.proof_duplicate hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  The two regions are read-only at the one precondition; each leaves the
part, so the second starts where the first did. -/
theorem PoolEqAtD16.commuteRo {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
    {c₁ : CTmD16 T Γ (.arr A) .reg} {c₂ : CTmD16 T Γ (.arr B) .reg} (r : CTmD16 T (B :: A :: Γ) l .reg)
    (hro₁ : CRoRegD16 c₁ P) (hro₂ : CRoRegD16 c₂ P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidRegD16 L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  PoolEqAtD16.proof_commuteRo hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
