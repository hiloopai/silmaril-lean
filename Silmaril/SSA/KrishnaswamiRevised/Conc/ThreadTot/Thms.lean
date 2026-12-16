module

public import Silmaril.SSA.Krishnaswami.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.ThreadTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ThreadTot.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the total mode.  The part of `P` goes to the child, and has no held cell.  The child
starts at the level of `Q` with no lock, and ends with a part of `Q` and no lock.  The parent keeps
the frame and gets the handle. -/
theorem CValidRegTRev.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CValidRegTRev (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidRegTRev L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegTRev L (.fork P Q c r) (P.assn.star F) :=
  CValidRegTRev.proof_fork hW1 hP hH hc hr

/-- `join`, in the total mode.  The handle is given up, and the part that the child ended with
arrives.  The level of `Q` is below the level of the thread and below its lockset. -/
theorem CValidRegTRev.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} (hb : Below Q.lv m₀ O₀)
    (hr : CValidRegTRev L r (((obsA T Γ m₀ O₀).star Q.assn).star F)) :
    CValidRegTRev L (.join v r) (((obsA T Γ m₀ O₀).star (handle v Q)).star F) :=
  CValidRegTRev.proof_join hW1 hb hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidRegTRev.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegTRev L r F) :
    CValidRegTRev L (.detach v r) ((handle v Q).star F) :=
  CValidRegTRev.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and has no held cell.  The thread gets the whole
of the lock. -/
theorem CValidRegTRev.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTRev L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegTRev L (.newlock R r) (R.assn.star F) :=
  CValidRegTRev.proof_newlock hW1 hR hH hr

/-- `acquire`, in the total mode.  The fraction of the thread becomes a `held`, and the part of the
lock arrives.  The level of `R` is below the level of the thread and below its lockset, and
goes into the lockset. -/
theorem CValidRegTRev.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hb : Below R.lv m₀ O₀)
    (hr : CValidRegTRev L r ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CValidRegTRev L (.acquire v r) (((obsA T Γ m₀ O₀).star (lockARev x hx hx' v R)).star F) :=
  CValidRegTRev.proof_acquire hW1 hb hr

/-- `release`.  The part of `R` goes back, and has no held cell.  The `held` becomes a fraction
again, and the lockset loses the level of `R`. -/
theorem CValidRegTRev.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTRev L r (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CValidRegTRev L (.release v r)
      ((((obsA T Γ m₀ O₀).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  CValidRegTRev.proof_release hW1 hH hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidRegTRev.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidRegTRev L r (R.assn.star F)) :
    CValidRegTRev L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  CValidRegTRev.proof_destroy hW1 hr

end Ref

end SSA
