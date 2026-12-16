module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqCong.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSem.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {E : EqSemD16 T} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Actions and the ghost step -/

/-- cong-op -/
theorem CEqReg9BA.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqReg9BA E L.wk r r' ((liftAD16 T (sp.postAt v.lg e)).star F.wk)) :
    CEqReg9BA E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v.lg e)).star F) :=
  CEqReg9BA.proof_op hE hW1 hI hL sp hsp v e hr

/-- cong-op, for an action whose result is fresh -/
theorem CEqReg9BA.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : SpecD16 I f) (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssnD16 T Γ} {r r' : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqReg9BA E L.wk r r' (((liftAD16 T (sp.postAt v.lg e)).star F.wk).and AssnD16.fresh)) :
    CEqReg9BA E L (.op f v r) (.op f v r') ((liftAD16 T (sp.preAt v.lg e)).star F) :=
  CEqReg9BA.proof_opFresh hE hW1 hI hL sp hsp v e hr

/-- cong-observe.  `P` is functional. -/
theorem CEqReg9BA.observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : CAssnD16 T Γ}
    {r r' : CTm9BA T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftAD16 T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hr : CEqReg9BA E L.wk r r' (((liftAD16 T (P.subst e)).star F).wk.and (AssnD16.eqTop e))) :
    CEqReg9BA E L (.observe A P r) (.observe A P r') ((liftAD16 T (P.subst e)).star F) :=
  CEqReg9BA.proof_observe hE hW1 e hfun hr

/-! ### Threads and locks -/

/-- cong-join -/
theorem CEqReg9BA.join {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm9BA T Γ ξ l .reg} (hr : CEqReg9BA E L r r' (Q.assn.star F)) :
    CEqReg9BA E L (.join v r) (.join v r') ((handleD16 v.lg Q).star F) :=
  CEqReg9BA.proof_join hE hW1 hr

/-- cong-detach -/
theorem CEqReg9BA.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm9BA T Γ ξ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqReg9BA E L r r' F) : CEqReg9BA E L (.detach v r) (.detach v r') ((handleD16 v.lg Q).star F) :=
  CEqReg9BA.proof_detach hE hW1 he hr

/-- cong-newlock -/
theorem CEqReg9BA.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r r' : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEqReg9BA E L.wk r r' ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqReg9BA E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqReg9BA.proof_newlock hE hW1 hR hr

/-- cong-acquire -/
theorem CEqReg9BA.acquire {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg9BA E L r r' ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
      (heldAD16 x hx hx' v.lg R)).star F)) :
    CEqReg9BA E L (.acquire v r) (.acquire v r')
        (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v.lg R)).star F) :=
  CEqReg9BA.proof_acquire hE hW1 hr

/-- cong-release -/
theorem CEqReg9BA.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg9BA E L r r' (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v.lg R)).star F)) :
    CEqReg9BA E L (.release v r) (.release v r')
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v.lg R)).star F) :=
  CEqReg9BA.proof_release hE hW1 hr

/-- cong-destroy -/
theorem CEqReg9BA.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm9BA T Γ ξ l .reg} (hr : CEqReg9BA E L r r' (R.assn.star F)) :
    CEqReg9BA E L (.destroy v r) (.destroy v r') ((lockAD16 1 one_pos (le_refl 1) v.lg R).star F) :=
  CEqReg9BA.proof_destroy hE hW1 hr

/-- cong-fork.  The children are equal at the type of the child, the parents at the type of the
parent. -/
theorem CEqReg9BA.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c c' : CTm9BA T Γ ξ (.arr .unit) .reg} {r r' : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEqReg9BA E (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEqReg9BA E L.wk r r' ((handleD16 (.var .z) Q.wk).star F.wk)) :
    CEqReg9BA E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) :=
  CEqReg9BA.proof_fork hE hW1 hP hc hr

end Ref

end SSA
