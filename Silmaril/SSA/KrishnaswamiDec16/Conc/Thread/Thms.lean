module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Thread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Thread.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- The newest variable, at an environment. -/
theorem val_var_zD16 {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.val (.var .z) ((γ, a) : I.env (A :: Γ)) = a :=
  proof_val_var_zD16 γ a

/-- The names of the element of a name are that name. -/
theorem NameTyD16.supp_of {b : S.Base} (N : NameTyD16 I b) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.of a) ⊆ {a} :=
  NameTyD16.proof_supp_of N a

namespace CTmD16

variable {l : S.LTy}

theorem den_fork (P Q : FmlInD16 T Γ) (c : CTmD16 T Γ (.arr .unit) .reg)
    (r : CTmD16 T (.base T.tid :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.fork P Q c r).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Sum.elim (fun a => r.den (γ, T.tidN.of a))
          fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT) :=
  proof_den_fork P Q c r γ

theorem den_join (v : Tm S .pure Γ (.base T.tid)) (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.join v r).den γ =
      Tree.node (⟨.inr .join, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_join v r γ

theorem den_detach (v : Tm S .pure Γ (.base T.tid)) (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.detach v r).den γ =
      Tree.node (⟨.inr .detach, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_detach v r γ

theorem den_newlock (R : FmlInD16 T Γ) (r : CTmD16 T (.base T.lck :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.newlock R r).den γ =
      Tree.node (⟨.inr .newlock, R.at γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun ℓ => r.den (γ, T.lckN.of ℓ) :=
  proof_den_newlock R r γ

theorem den_acquire (v : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.acquire v r).den γ =
      Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_acquire v r γ

theorem den_release (v : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.release v r).den γ =
      Tree.node (⟨.inr .release, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_release v r γ

theorem den_destroy (v : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    (CTmD16.destroy v r).den γ =
      Tree.node (⟨.inr .destroy, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_destroy v r γ

end CTmD16

section Rules

variable {l : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- A part with no state, no token and the obligation token `o`, beside a part with no obligation
token. -/
theorem join_obsD16 (p : Part 𝔸 W T.Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W T.Fml) (p, Obs.none) (p, o) :=
  proof_join_obsD16 p o

/-- Two parts with no obligation token, beside each other. -/
theorem join_noneD16 {p p' pp : Part 𝔸 W T.Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W T.Fml) (p', o) (pp, o) :=
  proof_join_noneD16 h o

/-- (W1) for parts: the names of a join. -/
theorem psuppD16 (hW1 : NomSepAlg.W1 𝔸 W) {a b c : Part 𝔸 W T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_psuppD16 hW1 h

/-- A cell has the same names held or not. -/
theorem supp_cell_setHeldD16 (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell W ℓ (cl.setHeld b)) = supp (cell W ℓ cl) :=
  proof_supp_cell_setHeldD16 ℓ cl b

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CValidRegD16.fork {P Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {φ : Fx}
    {c : CTmD16 T Γ (.arr .unit) .reg} {r : CTmD16 T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hc : CValidRegD16 (.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ) c
      (((obsAD16 T Γ Q.lv ∅).star P.assn).and (P.assn.star F).ceil))
    (hr : CValidRegD16 L.wk r ((handleD16 (.var .z) Q.wk).star F.wk)) :
    CValidRegD16 L (.fork P Q c r) (P.assn.star F) :=
  CValidRegD16.proof_fork hW1 hP hc hr

/-- `join`, in the partial mode.  The handle is given up, and the part that the child ended with
arrives. -/
theorem CValidRegD16.join {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} (hr : CValidRegD16 L r (Q.assn.star F)) :
    CValidRegD16 L (.join v r) ((handleD16 v Q).star F) :=
  CValidRegD16.proof_join hW1 hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidRegD16.detach {Q : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTmD16 T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidRegD16 L r F) :
    CValidRegD16 L (.detach v r) ((handleD16 v Q).star F) :=
  CValidRegD16.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CValidRegD16.newlock {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {r : CTmD16 T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ))
    (hr : CValidRegD16 L.wk r ((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidRegD16 L (.newlock R r) (R.assn.star F) :=
  CValidRegD16.proof_newlock hW1 hR hr

/-- `acquire`.  The fraction of the thread becomes a `held`, and the part of the lock arrives.  The
lockset of the `obs` gets the level of `R`. -/
theorem CValidRegD16.acquire {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegD16 L r ((((obsAD16 T Γ m (insert R.lv O)).star R.assn).star
      (heldAD16 x hx hx' v R)).star F)) :
    CValidRegD16 L (.acquire v r) (((obsAD16 T Γ m O).star (lockAD16 x hx hx' v R)).star F) :=
  CValidRegD16.proof_acquire hW1 hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CValidRegD16.release {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidRegD16 L r (((obsAD16 T Γ m (O.erase R.lv)).star (lockAD16 x hx hx' v R)).star F)) :
    CValidRegD16 L (.release v r)
      ((((obsAD16 T Γ m O).star R.assn).star (heldAD16 x hx hx' v R)).star F) :=
  CValidRegD16.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidRegD16.destroy {R : FmlInD16 T Γ} {F : CAssnD16 T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTmD16 T Γ l .reg} (hr : CValidRegD16 L r (R.assn.star F)) :
    CValidRegD16 L (.destroy v r) ((lockAD16 1 one_pos (le_refl 1) v R).star F) :=
  CValidRegD16.proof_destroy hW1 hr

end Rules

end Ref

end SSA
