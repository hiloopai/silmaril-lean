module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Local.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The field `acquireRelease` of `PoolThreadLaws`. -/
theorem poolLaw_acquireRelease9BA (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlInD16 T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg)
    (hv : CValidReg9BA L (.acquire v (.release v r))
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg9BA L r (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAt9BA (.acquire v (.release v r)) r
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F) :=
  proof_poolLaw_acquireRelease9BA hE hW1 R v r hv hv'

/-- The field `forkFirst` of `PoolThreadLaws`. -/
theorem poolLaw_forkFirst9BA (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlg9BA T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) {c : CTm9BA T Γ ξ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTm9BA T Γ ξ (.arr A) .reg) (r : CTm9BA T (A :: Γ) ξ.c l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudg9BA.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidReg9BA L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) P₀)
    (hv' : CValidReg9BA L (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAt9BA (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm9BA.wk (.slet (.lam r) d))) c) P₀ :=
  proof_poolLaw_forkFirst9BA hE hI hW1 hL P Q d r hc hΦ hent hct hv hv'

/-- The field `forkPast` of `PoolThreadLaws`. -/
theorem poolLaw_forkPast9BA (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlg9BA T}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) (c : CTm9BA T Γ ξ (.arr .unit) .reg) {d : CTm9BA T Γ ξ (.arr A) .reg}
    {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTm9BA T (A :: .base T.tid :: Γ) ξ.c.c l .reg)
    (hd : d.Local) (hdt : (CJudg9BA.reg .tot Ld d F εd).Valid Es)
    (hv : CValidReg9BA L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidReg9BA L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAt9BA (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  proof_poolLaw_forkPast9BA hE hI hW1 hL P Q c r hd hdt hv hv'

/-- **The goals for the laws of threads and locks hold** (equations.md 4.12), at a model whose
machine is equivariant, invents no name, and has only actions that do not consult the frame, with
(W1). -/
theorem poolThreadLaws9BA (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) (𝓔 : CEffAlg9BA T) :
    PoolThreadLaws9BA T Es 𝓔 :=
  proof_poolThreadLaws9BA hE hI hW1 hL Es 𝓔

end Ref

end SSA
