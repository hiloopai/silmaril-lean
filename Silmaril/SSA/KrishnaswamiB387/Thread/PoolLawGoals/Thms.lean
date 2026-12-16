module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The field `forkFirst` of `PoolThreadLaws`. -/
theorem poolLaw_forkFirst (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T}
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P₀ Φ : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) {c : CTmD16 T Γ (.arr .unit) .reg} {φ : Fx} {εc : 𝓔.E Γ}
    (d : CTmD16 T Γ (.arr A) .reg) (r : CTmD16 T (A :: Γ) l .reg) (hc : c.Local)
    (hΦ : Φ.IsPure) (hent : P₀.Entails Φ)
    (hct : (CJudgD16.reg .tot (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc).Valid Es)
    (hv : CValidRegD16 L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)) P₀)
    (hv' : CValidRegD16 L (.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAtD16 (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
      (.slet (.lam (CTmD16.wk (.slet (.lam r) d))) c) P₀ :=
  proof_poolLaw_forkFirst hE hI hW1 hL P Q d r hc hΦ hent hct hv hv'

/-- The field `forkPast` of `PoolThreadLaws`. -/
theorem poolLaw_forkPast (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T}
    {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {A : S.Ty}
    (P Q : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg) {d : CTmD16 T Γ (.arr A) .reg}
    {Ld : LTyRD16 T.parts Γ (.arr A)} {εd : 𝓔.E Γ} (r : CTmD16 T (A :: .base T.tid :: Γ) l .reg)
    (hd : d.Local) (hdt : (CJudgD16.reg .tot Ld d F εd).Valid Es)
    (hv : CValidRegD16 L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hv' : CValidRegD16 L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d)
      (P.assn.star F)) :
    PoolEqAtD16 (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F) :=
  proof_poolLaw_forkPast hE hI hW1 hL P Q c r hd hdt hv hv'

/-- **The goals for the laws of threads and locks hold** (equations.md 4.12), at a model whose
machine is equivariant, invents no name, and has only actions that do not consult the frame, with
(W1). -/
theorem poolThreadLaws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (Es : EffSemD16 I) (𝓔 : CEffAlgD16 T) :
    PoolThreadLawsD16 T Es 𝓔 :=
  proof_poolThreadLaws hE hI hW1 hL Es 𝓔

end Ref

end SSA
