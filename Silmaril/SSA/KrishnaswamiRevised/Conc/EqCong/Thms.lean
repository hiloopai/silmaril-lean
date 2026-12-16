module

public import Silmaril.SSA.Krishnaswami.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {E : EqSemRev T} {l : S.LTy}
  {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Actions and ghost steps -/

/-- cong-op -/
theorem CEqRegRev.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' ((liftA T (sp.postAt v e)).star F.wk)) :
    CEqRegRev E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqRegRev.proof_op hE hW1 hI hL sp hsp v e hr

/-- cong-op, for an action whose result is fresh -/
theorem CEqRegRev.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    CEqRegRev E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqRegRev.proof_opFresh hE hW1 hI hL sp hsp v e hr

/-- cong-inhale -/
theorem CEqRegRev.inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (hr : CEqRegRev E L.wk r r' ((liftA T P).star F.wk)) :
    CEqRegRev E L (.inhale A P r) (.inhale A P r') F :=
  CEqRegRev.proof_inhale hE hW1 hr

/-- cong-exhale.  `P` is determinate. -/
theorem CEqRegRev.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CEqRegRev E L.wk r r' (F.wk.and (Assn.eqTop e))) :
    CEqRegRev E L (.exhale A P r) (.exhale A P r') ((liftA T (P.subst e)).star F) :=
  CEqRegRev.proof_exhale hE hW1 e hdet hr

/-- cong-observe.  `P` is functional. -/
theorem CEqRegRev.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CEqRegRev E L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CEqRegRev E L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F) :=
  CEqRegRev.proof_observe hE hW1 e hfun hr

/-- cong-new -/
theorem CEqRegRev.new {P : CAssn T Γ} {r r' : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CEqRegRev E L.wk r r' (P.wk.and Assn.fresh)) : CEqRegRev E L (.new r) (.new r') P :=
  CEqRegRev.proof_new hE hW1 hr

/-! ### Threads and locks -/

/-- cong-join -/
theorem CEqRegRev.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (hr : CEqRegRev E L r r' (Q.assn.star F)) :
    CEqRegRev E L (.join v r) (.join v r') ((handle v Q).star F) :=
  CEqRegRev.proof_join hE hW1 hr

/-- cong-detach -/
theorem CEqRegRev.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqRegRev E L r r' F) : CEqRegRev E L (.detach v r) (.detach v r') ((handle v Q).star F) :=
  CEqRegRev.proof_detach hE hW1 he hr

/-- cong-newlock -/
theorem CEqRegRev.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r r' : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CEqRegRev E L.wk r r' ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqRegRev E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqRegRev.proof_newlock hE hW1 hR hr

/-- cong-acquire -/
theorem CEqRegRev.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRev E L r r' ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CEqRegRev E L (.acquire v r) (.acquire v r') (((obsA T Γ m O).star (lockARev x hx hx' v R)).star F) :=
  CEqRegRev.proof_acquire hE hW1 hr

/-- cong-release -/
theorem CEqRegRev.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRev E L r r' (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CEqRegRev E L (.release v r) (.release v r')
      ((((obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  CEqRegRev.proof_release hE hW1 hr

/-- cong-destroy -/
theorem CEqRegRev.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} (hr : CEqRegRev E L r r' (R.assn.star F)) :
    CEqRegRev E L (.destroy v r) (.destroy v r') ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  CEqRegRev.proof_destroy hE hW1 hr

/-- cong-fork.  The children are equal at the type of the child, the parents at the type of the
parent. -/
theorem CEqRegRev.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CEqRegRev E (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CEqRegRev E L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) :
    CEqRegRev E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) :=
  CEqRegRev.proof_fork hE hW1 hP hc hr

end Ref

end SSA
