module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqPoolRoCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **`discard`.**  The region that is left out is read-only, and valid in the total mode: its
first segment ends. -/
theorem PoolEqAt.discard {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Lc : LTyR T.parts Γ (.arr A)} {c : CTm T Γ (.arr A) .reg} (r : CTm T Γ l .reg)
    (hro : CRoReg c P) (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    PoolEqAt (.slet (.lam r.wk) c) r P :=
  PoolEqAt.proof_discard hE hI hW1 hL r hro htot hv hv'

/-- **`duplicate`.**  It does not need `det`: the result of a read-only first segment is fixed by
the part. -/
theorem PoolEqAt.duplicate {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {c : CTm T Γ (.arr A) .reg} (r : CTm T (A :: A :: Γ) l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  PoolEqAt.proof_duplicate hE hI hW1 hL r hro hv hv'

/-- **`commute-ro`.**  The two regions are read-only at the one precondition; each leaves the
part, so the second starts where the first did. -/
theorem PoolEqAt.commuteRo {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {c₁ : CTm T Γ (.arr A) .reg} {c₂ : CTm T Γ (.arr B) .reg} (r : CTm T (B :: A :: Γ) l .reg)
    (hro₁ : CRoReg c₁ P) (hro₂ : CRoReg c₂ P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P :=
  PoolEqAt.proof_commuteRo hE hI hW1 hL r hro₁ hro₂ hv hv'

end Laws

end Ref

end SSA
