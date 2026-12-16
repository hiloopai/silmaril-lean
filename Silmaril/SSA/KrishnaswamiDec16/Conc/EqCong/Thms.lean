module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {E : EqSemD16 T} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Actions and the ghost step -/

/-- cong-op -/
theorem CEqRegD16.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegD16 E L.wk r r' ((liftAD16 T (sp.postAt v e)).star F.wk)) :
    CEqRegD16 E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v e)).star F) :=
  CEqRegD16.proof_op hE hW1 hI hL sp hsp v e hr

/-- cong-op, for an action whose result is fresh -/
theorem CEqRegD16.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTmD16 T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegD16 E L.wk r r' (((liftAD16 T (sp.postAt v e)).star F.wk).and AssnD16.fresh)) :
    CEqRegD16 E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v e)).star F) :=
  CEqRegD16.proof_opFresh hE hW1 hI hL sp hsp v e hr

/-- cong-observe.  `P` is functional. -/
theorem CEqRegD16.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r r' : CTmD16 T (A :: Γ) l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : CEqRegD16 E L.wk r r' (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    CEqRegD16 E L (.observe A P r) (.observe A P r') ((liftAD16 T (P.subst e)).star F) :=
  CEqRegD16.proof_observe hE hW1 e hfun hr

/-! ### Threads and locks -/

/-- cong-join -/
theorem CEqRegD16.join {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTmD16 T Γ l .reg} (hr : CEqRegD16 E L r r' (Q.assn.star F)) :
    CEqRegD16 E L (.join v r) (.join v r') ((handleD16 v Q).star F) :=
  CEqRegD16.proof_join hE hW1 hr

/-- cong-detach -/
theorem CEqRegD16.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTmD16 T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqRegD16 E L r r' F) : CEqRegD16 E L (.detach v r) (.detach v r') ((handleD16 v Q).star F) :=
  CEqRegD16.proof_detach hE hW1 he hr

/-- cong-newlock -/
theorem CEqRegD16.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r r' : CTmD16 T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEqRegD16 E L.wk r r' ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqRegD16 E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqRegD16.proof_newlock hE hW1 hR hr

/-- cong-acquire -/
theorem CEqRegD16.acquire {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegD16 E L r r' ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
      (heldAD16 x hx hx' v R)).star F)) :
    CEqRegD16 E L (.acquire v r) (.acquire v r') (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v R)).star F) :=
  CEqRegD16.proof_acquire hE hW1 hr

/-- cong-release -/
theorem CEqRegD16.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegD16 E L r r' (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v R)).star F)) :
    CEqRegD16 E L (.release v r) (.release v r')
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v R)).star F) :=
  CEqRegD16.proof_release hE hW1 hr

/-- cong-destroy -/
theorem CEqRegD16.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTmD16 T Γ l .reg} (hr : CEqRegD16 E L r r' (R.assn.star F)) :
    CEqRegD16 E L (.destroy v r) (.destroy v r') ((lockAD16 1 one_pos (le_refl 1) v R).star F) :=
  CEqRegD16.proof_destroy hE hW1 hr

/-- cong-fork.  The children are equal at the type of the child, the parents at the type of the
parent. -/
theorem CEqRegD16.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c c' : CTmD16 T Γ (.arr .unit) .reg} {r r' : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEqRegD16 E (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEqRegD16 E L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk)) :
    CEqRegD16 E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) :=
  CEqRegD16.proof_fork hE hW1 hP hc hr

end Ref

end SSA
