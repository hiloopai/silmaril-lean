module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.ThreadTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ThreadTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- The postcondition of a region whose part has an `obs` does not depend on the lockset at the
start. -/
theorem postT_obsD16 (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (m : WithTop ℕ) (O₁ O₂ O O' O'' : Finset ℕ) :
    postTD16 L γ (Obs.obs m O₁) O O'' ⊆ postTD16 L γ (Obs.obs m O₂) O' O'' :=
  proof_postT_obsD16 L γ m O₁ O₂ O O' O''

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the total mode.  The part of `P` goes to the child, and has no held cell.  The child
starts at the level of `Q` with no lock, and ends with a part of `Q` and no lock.  The parent keeps
the frame and gets the handle. -/
theorem CValidRegTD16.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hH : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CValidRegTD16 (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CValidRegTD16 L.wk r ((handleD16 (.var .z) Q.wk).star F.wk)) :
    CValidRegTD16 L (.fork P Q c r) (P.assn.star F) :=
  CValidRegTD16.proof_fork hW1 hP hH hc hr

/-- `join`, in the total mode.  The handle is given up, and the part that the child ended with
arrives.  The level of `Q` is below the level of the thread and below its lockset. -/
theorem CValidRegTD16.join {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} (hb : Below Q.lv m₀ O₀)
    (hr : CValidRegTD16 L r (((obsAD16 T Γ m₀ O₀).star Q.assn).star F)) :
    CValidRegTD16 L (.join v r) (((obsAD16 T Γ m₀ O₀).star (handleD16 v Q)).star F) :=
  CValidRegTD16.proof_join hW1 hb hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidRegTD16.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegTD16 L r F) :
    CValidRegTD16 L (.detach v r) ((handleD16 v Q).star F) :=
  CValidRegTD16.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and has no held cell.  The thread gets the whole
of the lock. -/
theorem CValidRegTD16.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r : CTmD16 T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hH : ∀ γ, ((R.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTD16 L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegTD16 L (.newlock R r) (R.assn.star F) :=
  CValidRegTD16.proof_newlock hW1 hR hH hr

/-- `acquire`, in the total mode.  The fraction of the thread becomes a `held`, and the part of the
lock arrives.  The level of `R` is below the level of the thread and below its lockset, and
goes into the lockset. -/
theorem CValidRegTD16.acquire {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hb : Below R.lv m₀ O₀)
    (hr : CValidRegTD16 L r ((((obsAD16 T Γ m₀ (insert R.lv O₀)).star R.assn).star
      (heldAD16 x hx hx' v R)).star F)) :
    CValidRegTD16 L (.acquire v r) (((obsAD16 T Γ m₀ O₀).star (lockAD16 x hx hx' v R)).star F) :=
  CValidRegTD16.proof_acquire hW1 hb hr

/-- `release`.  The part of `R` goes back, and has no held cell.  The `held` becomes a fraction
again, and the lockset loses the level of `R`. -/
theorem CValidRegTD16.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {m₀ : WithTop ℕ} {O₀ : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hH : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (hr : CValidRegTD16 L r (((obsAD16 T Γ m₀ (O₀.erase R.lv)).star (lockAD16 x hx hx' v R)).star F)) :
    CValidRegTD16 L (.release v r)
      ((((obsAD16 T Γ m₀ O₀).star R.assn).star (heldAD16 x hx hx' v R)).star F) :=
  CValidRegTD16.proof_release hW1 hH hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidRegTD16.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} (hr : CValidRegTD16 L r (R.assn.star F)) :
    CValidRegTD16 L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v R).star F) :=
  CValidRegTD16.proof_destroy hW1 hr

end Ref

end SSA
