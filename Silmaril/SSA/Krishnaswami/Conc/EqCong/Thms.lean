module

public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqCong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Congruence for the formers with a node (equations.md 4.4, 4.8, 4.12; theorems.md (L4))

From an equality of thread trees at a part (`EqSem`, `Conc/EqSem.lean`).

* An action (`CEqReg.op`, `CEqReg.opFresh`), a ghost step (`CEqReg.inhale`, `CEqReg.exhale`,
  `CEqReg.observe`, `CEqReg.new`), and `join`, `detach`, `newlock`, `acquire`, `release`, `destroy`: the
  node alone has the type of its rule with the stoup as its exit, so it is equal to itself
  (`refl`), and the continuations are equal at its exit (`bind`).  No field for the node is used.
* `CEqReg.fork`: the field `fork`.  The split of the part is the one of the typing, because `P` is
  precise.  The child is its body and then `stop`: `bind`, and `refl` for `stop` at a part of `Q`.

The side conditions are those of the typing rules (`Conc/Sound.lean`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {E : EqSem T} {l : S.LTy}
  {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-! ### Actions and ghost steps -/

/-- cong-op -/
theorem CEqReg.op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) {fr : Prop} (hsp : sp.Valid fr) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqReg E L.wk r r' ((liftA T (sp.postAt v e)).star F.wk)) :
    CEqReg E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqReg.proof_op hE hW1 hI hL sp hsp v e hr

/-- cong-op, for an action whose result is fresh -/
theorem CEqReg.opFresh (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a) {f : S.EOp}
    (sp : Spec I f) (hsp : sp.Valid True) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) l .reg}
    (hr : CEqReg E L.wk r r' (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh)) :
    CEqReg E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v e)).star F) :=
  CEqReg.proof_opFresh hE hW1 hI hL sp hsp v e hr

/-- cong-inhale -/
theorem CEqReg.inhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (hr : CEqReg E L.wk r r' ((liftA T P).star F.wk)) :
    CEqReg E L (.inhale A P r) (.inhale A P r') F :=
  CEqReg.proof_inhale hE hW1 hr

/-- cong-exhale.  `P` is determinate. -/
theorem CEqReg.exhale {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : CEqReg E L.wk r r' (F.wk.and (Assn.eqTop e))) :
    CEqReg E L (.exhale A P r) (.exhale A P r') ((liftA T (P.subst e)).star F) :=
  CEqReg.proof_exhale hE hW1 e hdet hr

/-- cong-observe.  `P` is functional. -/
theorem CEqReg.observe {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : CEqReg E L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CEqReg E L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F) :=
  CEqReg.proof_observe hE hW1 e hfun hr

/-- cong-new -/
theorem CEqReg.new {P : CAssn T Γ} {r r' : CTm T (.base I.loc :: Γ) l .reg}
    (hr : CEqReg E L.wk r r' (P.wk.and Assn.fresh)) : CEqReg E L (.new r) (.new r') P :=
  CEqReg.proof_new hE hW1 hr

/-! ### Threads and locks -/

/-- cong-join -/
theorem CEqReg.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (hr : CEqReg E L r r' (Q.assn.star F)) :
    CEqReg E L (.join v r) (.join v r') ((handle v Q).star F) :=
  CEqReg.proof_join hE hW1 hr

/-- cong-detach -/
theorem CEqReg.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r r' : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqReg E L r r' F) : CEqReg E L (.detach v r) (.detach v r') ((handle v Q).star F) :=
  CEqReg.proof_detach hE hW1 he hr

/-- cong-newlock -/
theorem CEqReg.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r r' : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CEqReg E L.wk r r' ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqReg E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  CEqReg.proof_newlock hE hW1 hR hr

/-- cong-acquire -/
theorem CEqReg.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg E L r r' ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v R)).star F)) :
    CEqReg E L (.acquire v r) (.acquire v r') (((obsA T Γ m O).star (lockA x hx hx' v R)).star F) :=
  CEqReg.proof_acquire hE hW1 hr

/-- cong-release -/
theorem CEqReg.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqReg E L r r' (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v R)).star F)) :
    CEqReg E L (.release v r) (.release v r')
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v R)).star F) :=
  CEqReg.proof_release hE hW1 hr

/-- cong-destroy -/
theorem CEqReg.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r r' : CTm T Γ l .reg} (hr : CEqReg E L r r' (R.assn.star F)) :
    CEqReg E L (.destroy v r) (.destroy v r') ((lockA 1 one_pos (le_refl 1) v R).star F) :=
  CEqReg.proof_destroy hE hW1 hr

/-- cong-fork.  The children are equal at the type of the child, the parents at the type of the
parent. -/
theorem CEqReg.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CEqReg E (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CEqReg E L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) :
    CEqReg E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) :=
  CEqReg.proof_fork hE hW1 hP hc hr

end Ref

end SSA
