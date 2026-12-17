module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiJudgRuns.Conc.EqCongRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqCongRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {E : EqSemRuns T}
  {l : S.LTy}
  {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a)
include hE hW1 hI hL

/-! ### Actions and the ghost step -/

/-- cong-op -/
theorem _root_.SSA.SC.CEqRegRuns.op {f : S.EOp}
    (sp : Spec I.toInterpretation f) {fr : Prop} (hsp : sp.Valid fr)
    (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqRegRuns E L.wk r r' ((liftA T (sp.postAt v.lg e)).star F.wk)) :
    CEqRegRuns E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v.lg e)).star F) :=
  JudgRunsProofs.CEqRegRuns.op hE hW1 hI hL sp hsp v e hr

/-- cong-op, for an action whose result is fresh -/
theorem _root_.SSA.SC.CEqRegRuns.opFresh {f : S.EOp}
    (sp : Spec I.toInterpretation f) (hsp : sp.Valid True) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ sp.G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : CEqRegRuns E L.wk r r' (((liftA T (sp.postAt v.lg e)).star F.wk).and Assn.fresh)) :
    CEqRegRuns E L (.op f v r) (.op f v r') ((liftA T (sp.preAt v.lg e)).star F) :=
  JudgRunsProofs.CEqRegRuns.opFresh hE hW1 hI hL sp hsp v e hr

/-- cong-observe.  `P` is functional.  The hypothesis `hobs` is the premise of the rule (plan
decision 68); the clause of SC does not use it. -/
theorem _root_.SSA.SC.CEqRegRuns.observe {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)}
    {F : CAssn T Γ}
    {r r' : CTm T (A :: Γ) ξ.g l .reg} (e : Tm S .pure Γ A)
    (hfun : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (hobs : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty →
      I.Observable A (P.fam γ))
    (hr : CEqRegRuns E L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    CEqRegRuns E L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F) :=
  JudgRunsProofs.CEqRegRuns.observe hE hW1 hI hL e hfun hobs hr

/-! ### Threads and locks -/

/-- cong-join -/
theorem _root_.SSA.SC.CEqRegRuns.join {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm T Γ ξ l .reg} (hr : CEqRegRuns E L r r' (Q.assn.star F)) :
    CEqRegRuns E L (.join v r) (.join v r') ((handle v.lg Q).star F) :=
  JudgRunsProofs.CEqRegRuns.join hE hW1 hI hL hr

/-- cong-detach -/
theorem _root_.SSA.SC.CEqRegRuns.detach {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r r' : CTm T Γ ξ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEqRegRuns E L r r' F) : CEqRegRuns E L (.detach v r) (.detach v r') ((handle v.lg Q).star F) :=
  JudgRunsProofs.CEqRegRuns.detach hE hW1 hI hL he hr

/-- cong-newlock -/
theorem _root_.SSA.SC.CEqRegRuns.newlock {R : FmlIn T Γ} {F : CAssn T Γ}
    {r r' : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEqRegRuns E L.wk r r' ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CEqRegRuns E L (.newlock R r) (.newlock R r') (R.assn.star F) :=
  JudgRunsProofs.CEqRegRuns.newlock hE hW1 hI hL hR hr

/-- cong-acquire -/
theorem _root_.SSA.SC.CEqRegRuns.acquire {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRuns E L r r' ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v.lg R)).star F)) :
    CEqRegRuns E L (.acquire v r) (.acquire v r')
        (((obsA T Γ m O).star (lockA x hx hx' v.lg R)).star F) :=
  JudgRunsProofs.CEqRegRuns.acquire hE hW1 hI hL hr

/-- cong-release -/
theorem _root_.SSA.SC.CEqRegRuns.release {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CEqRegRuns E L r r' (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F)) :
    CEqRegRuns E L (.release v r) (.release v r')
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v.lg R)).star F) :=
  JudgRunsProofs.CEqRegRuns.release hE hW1 hI hL hr

/-- cong-destroy -/
theorem _root_.SSA.SC.CEqRegRuns.destroy {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r r' : CTm T Γ ξ l .reg} (hr : CEqRegRuns E L r r' (R.assn.star F)) :
    CEqRegRuns E L (.destroy v r) (.destroy v r') ((lockA 1 one_pos (le_refl 1) v.lg R).star F) :=
  JudgRunsProofs.CEqRegRuns.destroy hE hW1 hI hL hr

/-- cong-fork.  The children are equal at the type of the child, the parents at the type of the
parent. -/
theorem _root_.SSA.SC.CEqRegRuns.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c c' : CTm T Γ ξ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEqRegRuns E (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CEqRegRuns E L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) :
    CEqRegRuns E L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F) :=
  JudgRunsProofs.CEqRegRuns.fork hE hW1 hI hL hP hc hr

end SSA.Designated.Ref

namespace SSA.Designated.SC.CEqRegRuns
export _root_.SSA.SC.CEqRegRuns (op opFresh observe join detach newlock acquire release destroy fork)
end SSA.Designated.SC.CEqRegRuns
