module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffThread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffThread.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSemD16 I}

section Rules

variable {l : S.LTy} {L : LTyRD16 T.parts Γ l}

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CEffReg9BA.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ δc δ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg9BA Es (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg9BA Es L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) δ) :
    CEffReg9BA Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffReg9BA.proof_fork hW1 hP hc hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CEffReg9BA.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)}
    {r : CTm9BA T Γ ξ l .reg} {δ : Fx} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp)
    (hr : CEffReg9BA Es L r F δ) :
    CEffReg9BA Es L (.detach v r) ((handleD16 v.lg Q).star F) (Fx.nbOnly.both δ) :=
  CEffReg9BA.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CEffReg9BA.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r : CTm9BA T (.base T.lck :: Γ) ξ.c l .reg}
    {δ : Fx} (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CEffReg9BA Es L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk) δ) :
    CEffReg9BA Es L (.newlock R r) (R.assn.star F) (Fx.nbOnly.both δ) :=
  CEffReg9BA.proof_newlock hW1 hR hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CEffReg9BA.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    {δ : Fx}
    (hr : CEffReg9BA Es L r (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v.lg R)).star F) δ) :
    CEffReg9BA Es L (.release v r)
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v.lg R)).star F) (Fx.nbOnly.both δ) :=
  CEffReg9BA.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CEffReg9BA.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm9BA T Γ ξ l .reg} {δ : Fx} (hr : CEffReg9BA Es L r (R.assn.star F) δ) :
    CEffReg9BA Es L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v.lg R).star F)
      (Fx.nbOnly.both δ) :=
  CEffReg9BA.proof_destroy hW1 hr

/-- fork, with the child typed as the total mode types it: it ends with no lock. -/
theorem CEffReg9BA.forkObs {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ δc δ : Fx}
    {c : CTm9BA T Γ ξ (.arr .unit) .reg} {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CEffReg9BA Es (.arr .unit ((obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil) δc)
    (hr : CEffReg9BA Es L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) δ) :
    CEffReg9BA Es L (.fork P Q c r) (P.assn.star F) (Fx.nbOnly.both (δc.both δ)) :=
  CEffReg9BA.proof_forkObs hW1 hP hc hr

end Rules

end Ref

end SSA
