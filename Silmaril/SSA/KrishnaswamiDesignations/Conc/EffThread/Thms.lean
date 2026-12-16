module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffThread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Thread.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EffThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffThread.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem _root_.SSA.Designated.SC.CEffReg.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg Es (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffReg Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffReg.proof_fork hW1 hP hc hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem _root_.SSA.Designated.SC.CEffReg.detach {Q : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffReg Es L r F δ) :
    CEffReg Es L (.detach v r) ((handle v.lg Q).star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem _root_.SSA.Designated.SC.CEffReg.newlock {R : FmlIn T Γ} {F : CAssn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffReg Es L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffReg Es L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_newlock hW1 hR hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem _root_.SSA.Designated.SC.CEffReg.release {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffReg Es L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v.lg R)).star F) δ) :
    CEffReg Es L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v.lg R)).star F) (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem _root_.SSA.Designated.SC.CEffReg.destroy {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (hr : CEffReg Es L r (R.assn.star F) δ) :
    CEffReg Es L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  _root_.SSA.Designated.SC.CEffReg.proof_destroy hW1 hr

omit hW1 in
/-- `(A ∗ B) ∗ F` entails `B ∗ (A ∗ F)`. -/
theorem star_swap (A B F : CAssn T Γ) : ((A.star B).star F).Entails (B.star (A.star F)) := by
  rintro γ w ⟨ab, f, ⟨a, b, ha, hb, hab⟩, hf, hj⟩
  obtain ⟨af, h1, h2⟩ := join_assoc (join_comm hab) hj
  exact ⟨b, af, hb, ⟨a, f, ha, hf, h1⟩, h2⟩

omit hW1 in
/-- `B ∗ (A ∗ F)` entails `(A ∗ B) ∗ F`. -/
theorem star_unswap (A B F : CAssn T Γ) : (B.star (A.star F)).Entails ((A.star B).star F) := by
  rintro γ w ⟨b, af, hb, ⟨a, f, ha, hf, haf⟩, hj⟩
  obtain ⟨ab, h1, h2⟩ := join_assoc (join_comm haf) (join_comm hj)
  exact ⟨ab, f, ⟨a, b, ha, hb, h1⟩, hf, join_comm h2⟩

/-- fork, with the child typed as the total mode types it: it ends with no lock. -/
theorem _root_.SSA.Designated.SC.CEffReg.forkObs {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ δc δ : Fx}
    {c : CTm T Γ ξ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg Es (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsA T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg Es L.wk r ((handle (.var .z) Q.wk).star F.wk) δ) :
    CEffReg Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  _root_.SSA.Designated.SC.CEffReg.proof_forkObs hW1 hP hc hr

end Rules

end Ref

end SSA.Designated
