module

public import Silmaril.SSA.Krishnaswami.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.Thread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Thread.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CValidRegRev.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidRegRev (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidRegRev L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidRegRev L (.fork P Q c r) (P.assn.star F) :=
  CValidRegRev.proof_fork hW1 hP hc hr

/-- `join`, in the partial mode.  The handle is given up, and the part that the child ended with
arrives. -/
theorem CValidRegRev.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (hr : CValidRegRev L r (Q.assn.star F)) :
    CValidRegRev L (.join v r) ((handle v Q).star F) :=
  CValidRegRev.proof_join hW1 hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidRegRev.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegRev L r F) :
    CValidRegRev L (.detach v r) ((handle v Q).star F) :=
  CValidRegRev.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CValidRegRev.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CValidRegRev L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegRev L (.newlock R r) (R.assn.star F) :=
  CValidRegRev.proof_newlock hW1 hR hr

/-- `acquire`.  The fraction of the thread becomes a `held`, and the part of the lock arrives.  The
lockset of the `obs` gets the level of `R`. -/
theorem CValidRegRev.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegRev L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldARev x hx hx' v R)).star F)) :
    CValidRegRev L (.acquire v r) (((obsA T Γ m O).star (lockARev x hx hx' v R)).star F) :=
  CValidRegRev.proof_acquire hW1 hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CValidRegRev.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegRev L r (((obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F)) :
    CValidRegRev L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F) :=
  CValidRegRev.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidRegRev.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidRegRev L r (R.assn.star F)) :
    CValidRegRev L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F) :=
  CValidRegRev.proof_destroy hW1 hr

end Rules

end Ref

end SSA
