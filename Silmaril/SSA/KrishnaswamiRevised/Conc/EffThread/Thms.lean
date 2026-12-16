module

public import Silmaril.SSA.Krishnaswami.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffThread.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {Es : EffSem I}

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CEffRegRev.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CEffRegRev Es (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn) δc)
    (hr : CEffRegRev Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegRev Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegRev.proof_fork hW1 hP hc hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CEffRegRev.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffRegRev Es L r F δ) :
    CEffRegRev Es L (.detach v r) ((handle v Q).star F) (Fx.nbOnly.both δ) :=
  CEffRegRev.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CEffRegRev.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    {δ : Fx} (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CEffRegRev Es L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffRegRev Es L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  CEffRegRev.proof_newlock hW1 hR hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CEffRegRev.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffRegRev Es L r (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F) δ) :
    CEffRegRev Es L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F) (Fx.nbOnly.both δ) :=
  CEffRegRev.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CEffRegRev.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {δ : Fx} (hr : CEffRegRev Es L r (R.assn.star F) δ) :
    CEffRegRev Es L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F)
      (Fx.nbOnly.both δ) :=
  CEffRegRev.proof_destroy hW1 hr

/-- fork, with the child typed as the total mode types it: it ends with no lock. -/
theorem CEffRegRev.forkObs {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CEffRegRev Es (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn) δc)
    (hr : CEffRegRev Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffRegRev Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegRev.proof_forkObs hW1 hP hc hr

end Rules

end Ref

end SSA
