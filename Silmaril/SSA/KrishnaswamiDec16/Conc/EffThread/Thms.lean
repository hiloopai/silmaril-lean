module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Thread.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffThread.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Es : EffSemD16 I}

section Rules

variable {l : S.LTy} {L : LTyRD16 T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CEffRegD16.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ δc δ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegD16 Es (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffRegD16 Es L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) δ) :
    CEffRegD16 Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegD16.proof_fork hW1 hP hc hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CEffRegD16.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffRegD16 Es L r F δ) :
    CEffRegD16 Es L (.detach v r) ((handleD16 v Q).star F) (Fx.nbOnly.both δ) :=
  CEffRegD16.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CEffRegD16.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r : CTmD16 T (.base T.lck :: Γ) l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffRegD16 Es L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffRegD16 Es L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  CEffRegD16.proof_newlock hW1 hR hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CEffRegD16.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffRegD16 Es L r (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v R)).star F) δ) :
    CEffRegD16 Es L (.release v r)
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v R)).star F) (Fx.nbOnly.both δ) :=
  CEffRegD16.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CEffRegD16.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {δ : Fx} (hr : CEffRegD16 Es L r (R.assn.star F) δ) :
    CEffRegD16 Es L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v R).star F)
      (Fx.nbOnly.both δ) :=
  CEffRegD16.proof_destroy hW1 hr

omit hW1 in
/-- `(A ∗ B) ∗ F` entails `B ∗ (A ∗ F)`. -/
theorem star_swapD16 (A B F : CAssnD16 T Γ) : ((A.star B).star F).Entails (B.star (A.star F)) := by
  rintro γ w ⟨ab, f, ⟨a, b, ha, hb, hab⟩, hf, hj⟩
  obtain ⟨af, h1, h2⟩ := join_assoc (join_comm hab) hj
  exact ⟨b, af, hb, ⟨a, f, ha, hf, h1⟩, h2⟩

omit hW1 in
/-- `B ∗ (A ∗ F)` entails `(A ∗ B) ∗ F`. -/
theorem star_unswapD16 (A B F : CAssnD16 T Γ) : (B.star (A.star F)).Entails ((A.star B).star F) := by
  rintro γ w ⟨b, af, hb, ⟨a, f, ha, hf, haf⟩, hj⟩
  obtain ⟨ab, h1, h2⟩ := join_assoc (join_comm haf) (join_comm hj)
  exact ⟨ab, f, ⟨a, b, ha, hb, h1⟩, hf, join_comm h2⟩

/-- fork, with the child typed as the total mode types it: it ends with no lock. -/
theorem CEffRegD16.forkObs {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ δc δ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffRegD16 Es (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffRegD16 Es L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) δ) :
    CEffRegD16 Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffRegD16.proof_forkObs hW1 hP hc hr

end Rules

end Ref

end SSA
