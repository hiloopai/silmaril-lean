module

public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.ThreadTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ThreadTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The typing rules of threads and locks, in the total mode (notes/concurrent/syntax.md 3.11)

Each rule is the clause of safety for its node, in the least relation with levels
(`Thread/SafeDTotLaws.lean`).  The conditions of the total mode are hypotheses: a part that moves
has no held cell, and a `join` or an `acquire` is below the level of the thread and below its
lockset.

* `CValidRegT.fork`: the child starts at the level of `Q` with no lock, and ends with no lock.
* `CValidRegT.join`, with the `obs` of the thread.  `CValidRegT.detach`.
* `CValidRegT.newlock`, `CValidRegT.acquire`, `CValidRegT.release`, `CValidRegT.destroy`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- The postcondition of a region whose part has an `obs` does not depend on the lockset at the
start. -/
theorem postT_obs (L : LTyR T.parts Γ l) (γ : I.env Γ) (m : WithTop ℕ) (O₁ O₂ O O' O'' : Finset ℕ) :
    postT L γ (Obs.obs m O₁) O O'' ⊆ postT L γ (Obs.obs m O₂) O' O'' :=
  proof_postT_obs L γ m O₁ O₂ O O' O''

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the total mode.  The part of `P` goes to the child, and has no held cell.  The child
starts at the level of `Q` with no lock, and ends with a part of `Q` and no lock.  The parent keeps
the frame and gets the handle. -/
theorem CValidRegT.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CValidRegT (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidRegT L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegT L (.fork P Q c r) (P.assn.star F) :=
  CValidRegT.proof_fork hW1 hP hH hc hr

/-- `join`, in the total mode.  The handle is given up, and the part that the child ended with
arrives.  The level of `Q` is below the level of the thread and below its lockset. -/
theorem CValidRegT.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} (hb : Below Q.lv m₀ O₀)
    (hr : CValidRegT L r (((obsA T Γ m₀ O₀).star Q.assn).star F)) :
    CValidRegT L (.join v r) (((obsA T Γ m₀ O₀).star (handle v Q)).star F) :=
  CValidRegT.proof_join hW1 hb hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidRegT.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegT L r F) :
    CValidRegT L (.detach v r) ((handle v Q).star F) :=
  CValidRegT.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and has no held cell.  The thread gets the whole
of the lock. -/
theorem CValidRegT.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ)) (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegT L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegT L (.newlock R r) (R.assn.star F) :=
  CValidRegT.proof_newlock hW1 hR hH hr

/-- `acquire`, in the total mode.  The fraction of the thread becomes a `held`, and the part of the
lock arrives.  The level of `R` is below the level of the thread and below its lockset, and
goes into the lockset. -/
theorem CValidRegT.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hb : Below R.lv m₀ O₀)
    (hr : CValidRegT L r ((((obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star
      (heldA x hx hx' v R)).star F)) :
    CValidRegT L (.acquire v r) (((obsA T Γ m₀ O₀).star (lockA x hx hx' v R)).star F) :=
  CValidRegT.proof_acquire hW1 hb hr

/-- `release`.  The part of `R` goes back, and has no held cell.  The `held` becomes a fraction
again, and the lockset loses the level of `R`. -/
theorem CValidRegT.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegT L r (((obsA T Γ m₀ (O₀.erase R.lv)).star (lockA x hx hx' v R)).star F)) :
    CValidRegT L (.release v r)
      ((((obsA T Γ m₀ O₀).star R.assn).star (heldA x hx hx' v R)).star F) :=
  CValidRegT.proof_release hW1 hH hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidRegT.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidRegT L r (R.assn.star F)) :
    CValidRegT L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v R).star F) :=
  CValidRegT.proof_destroy hW1 hr

end Ref

end SSA
