module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.SafetyNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyNode.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace SafeRel

variable (R : SafeRel T)

/-! ## The rules of the nodes (safety.md 2.3) -/

variable {R} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- op -/
theorem ValidReg.op {f : S.EOp} {sp : Spec I f} {fr : Prop} (ho : R.OpAt sp fr)
    (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : R.ValidReg L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk)) :
    R.ValidReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) :=
  ValidReg.proof_op ho v e hr

/-- op for an action whose result is fresh. -/
theorem ValidReg.opFresh {f : S.EOp} {sp : Spec I f} {fr : Prop} (ho : R.OpAt sp fr) (hf : fr)
    (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : R.ValidReg L.wk r (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh)) :
    R.ValidReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) :=
  ValidReg.proof_opFresh ho hf v e hr

/-- observe -/
theorem ValidReg.observe (ho : R.Observe) {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hobs : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → I.Observable A (P.fam γ))
    (hr : R.ValidReg L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    R.ValidReg L (.observe A P r) ((liftA T (P.subst e)).star F) :=
  ValidReg.proof_observe ho e hfun hobs hr

/-- fork, in the partial mode. -/
theorem ValidReg.fork (hk : R.Fork) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : R.ValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : R.ValidReg L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    R.ValidReg L (.fork P Q c r) (P.assn.star F) :=
  ValidReg.proof_fork hk hP hc hr

/-- fork, in the total mode. -/
theorem ValidReg.forkT (hk : R.ForkT) {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : R.ValidReg (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : R.ValidReg L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    R.ValidReg L (.fork P Q c r) (P.assn.star F) :=
  ValidReg.proof_forkT hk hP hH hc hr

/-- join, in the partial mode. -/
theorem ValidReg.join (hj : R.Join) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg}
    (hr : R.ValidReg L r (Q.assn.star F)) :
    R.ValidReg L (.join v r) ((handle v.lg Q).star F) :=
  ValidReg.proof_join hj hr

/-- join, in the total mode. -/
theorem ValidReg.joinT (hj : R.JoinT) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    (hb : Below Q.lv m O) (hr : R.ValidReg L r (((obsA T Γ m O).star Q.assn).star F)) :
    R.ValidReg L (.join v r) (((obsA T Γ m O).star (handle v.lg Q)).star F) :=
  ValidReg.proof_joinT hj hb hr

/-- detach -/
theorem ValidReg.detach (hd : R.Detach) {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg}
    (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : R.ValidReg L r F) :
    R.ValidReg L (.detach v r) ((handle v.lg Q).star F) :=
  ValidReg.proof_detach hd he hr

/-- newlock -/
theorem ValidReg.newlock {tot : Prop} (hn : R.Newlock tot) {Rf : FmlIn T Γ} {F : CAssn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (hR : ∀ γ, ((Rf.assn.star F).sat γ).Nonempty → Precise T.sem (Rf.at γ))
    (hH : tot → ∀ γ, ((Rf.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (Rf.at γ), NoHeld p)
    (hr : R.ValidReg L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) Rf.wk).star F.wk)) :
    R.ValidReg L (.newlock Rf r) (Rf.assn.star F) :=
  ValidReg.proof_newlock hn hR hH hr

/-- acquire -/
theorem ValidReg.acquire {tot : Prop} (ha : R.Acquire tot) {Rf : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} (hb : tot → Below Rf.lv m O)
    (hr : R.ValidReg L r ((((obsA T Γ m (insert Rf.lv O)).star Rf.assn).star
      (heldA x hx hx' v.lg Rf)).star F)) :
    R.ValidReg L (.acquire v r) (((obsA T Γ m O).star (lockA x hx hx' v.lg Rf)).star F) :=
  ValidReg.proof_acquire ha hb hr

/-- release -/
theorem ValidReg.release {tot : Prop} (hl : R.Release tot) {Rf : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
    {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} (hH : tot → ∀ γ, ∀ p ∈ T.sem (Rf.at γ), NoHeld p)
    (hr : R.ValidReg L r (((obsA T Γ m (O.erase Rf.lv)).star (lockA x hx hx' v.lg Rf)).star F)) :
    R.ValidReg L (.release v r)
      ((((obsA T Γ m O).star Rf.assn).star (heldA x hx hx' v.lg Rf)).star F) :=
  ValidReg.proof_release hl hH hr

/-- destroy -/
theorem ValidReg.destroy (hd : R.Destroy) {Rf : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)} {r : CTm T Γ ξ l .reg}
    (hr : R.ValidReg L r (Rf.assn.star F)) :
    R.ValidReg L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg Rf).star F) :=
  ValidReg.proof_destroy hd hr

end SafeRel

namespace Safety.Moded

variable {Sg : Specs I} (𝒮 : Safety.Moded T Sg) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-- forget-↓, for a region -/
theorem forgetReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : (𝒮.rel .tot).ValidReg L r P) :
    (𝒮.rel .part).ValidReg L r P := fun γ => 𝒮.forget (h γ)

/-- forget-↓, for a label term -/
theorem forgetLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (𝒮.rel .tot).ValidLab L t M) : (𝒮.rel .part).ValidLab L t M :=
  fun γ e => 𝒮.forget (s := supp γ ∪ supp e) (h γ e)

end Safety.Moded

end Ref

end SSA.Designated
