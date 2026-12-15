module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Thread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Thread.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The typing rules of threads and locks (notes/concurrent/syntax.md 3.11)

The seven rules, in the partial mode and with the effects left out.  Each is the clause of safety
for its node (`Thread/SafeDLaws.lean`).

* `NameTy.supp_of`: the names of the element of a name.
* `CTm.den_fork`, `den_join`, `den_detach`, `den_newlock`, `den_acquire`, `den_release`, `den_destroy`: the
  tree of a former is a node.  `Tree.stopT_eq`, `Tree.supports_stopT`.
* `CValidReg.fork`: the rule `fork` of the partial mode.  The child is typed in a stoup of its own,
  with one exit, at which it has `obs(_) ∗ Q`.  It starts with `obs(n, ∅) ∗ P`, for `n` the level of `Q`.
  `P` is precise.
* `CValidReg.join`: the rule `join` of the partial mode: no `obs` is asked.
* `CValidReg.detach`: for a formula whose meaning has only the empty part.
* `CValidReg.newlock`: `R` is precise.
* `CValidReg.acquire`, `CValidReg.release`: the lockset of the `obs` gets, and loses, the level of `R`.
* `CValidReg.destroy`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type} [DecidableEq 𝔸] {Fml : Type} [Nominal 𝔸 Fml] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type}

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The tree that stops its thread is the node `stop`. -/
theorem stopT_eq : (stopT : Tree (thrSigF 𝔸 Fml S).R X) =
    Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) fun e : PEmpty => e.elim :=
  proof_stopT_eq

/-- Every set of names supports the tree that stops its thread. -/
theorem supports_stopT [MulAction (FinPerm 𝔸) X] (s : Set 𝔸) :
    Supports s (stopT : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_supports_stopT s

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The newest variable, at an environment. -/
theorem val_var_z {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    I.val (.var .z) ((γ, a) : I.env (A :: Γ)) = a :=
  proof_val_var_z γ a

/-- The names of the element of a name are that name. -/
theorem NameTy.supp_of {b : S.Base} (N : NameTy I b) (a : 𝔸) :
    supp (𝔸 := 𝔸) (N.of a) ⊆ {a} :=
  NameTy.proof_supp_of N a

namespace CTm

variable {l : S.LTy}

theorem den_fork (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.fork P Q c r).den γ =
      Tree.node (⟨.inr .fork, (P.at γ, Q.at γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        (Sum.elim (fun a => r.den (γ, T.tidN.of a))
          fun _ => Tree.bind (c.den γ) fun _ => Tree.stopT) :=
  proof_den_fork P Q c r γ

theorem den_join (v : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.join v r).den γ =
      Tree.node (⟨.inr .join, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_join v r γ

theorem den_detach (v : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.detach v r).den γ =
      Tree.node (⟨.inr .detach, T.tidN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_detach v r γ

theorem den_newlock (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.newlock R r).den γ =
      Tree.node (⟨.inr .newlock, R.at γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun ℓ => r.den (γ, T.lckN.of ℓ) :=
  proof_den_newlock R r γ

theorem den_acquire (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.acquire v r).den γ =
      Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_acquire v r γ

theorem den_release (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.release v r).den γ =
      Tree.node (⟨.inr .release, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_release v r γ

theorem den_destroy (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.destroy v r).den γ =
      Tree.node (⟨.inr .destroy, T.lckN.nm (I.val v γ)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)
        fun _ => r.den γ :=
  proof_den_destroy v r γ

end CTm

section Rules

variable {l : S.LTy} {L : LTyR T.parts Γ l}

/-- A part with no state, no token and the obligation token `o`, beside a part with no obligation
token. -/
theorem join_obs (p : Part 𝔸 W T.Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W T.Fml) (p, Obs.none) (p, o) :=
  proof_join_obs p o

/-- Two parts with no obligation token, beside each other. -/
theorem join_none {p p' pp : Part 𝔸 W T.Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W T.Fml) (p', o) (pp, o) :=
  proof_join_none h o

/-- (W1) for parts: the names of a join. -/
theorem psupp (hW1 : NomSepAlg.W1 𝔸 W) {a b c : Part 𝔸 W T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_psupp hW1 h

/-- A cell has the same names held or not. -/
theorem supp_cell_setHeld (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell W ℓ (cl.setHeld b)) = supp (cell W ℓ cl) :=
  proof_supp_cell_setHeld ℓ cl b

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- `fork`, in the partial mode.  The part of `P` goes to the child, which ends with a part of `Q`;
the parent keeps the frame and gets the handle. -/
theorem CValidReg.fork {P Q : FmlIn T Γ} {F : CAssn T Γ} {φ : Fx}
    {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
    (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CValidReg (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn))
    (hr : CValidReg L.wk r ((handle (.var .z) Q.wk).star F.wk)) :
    CValidReg L (.fork P Q c r) (P.assn.star F) :=
  CValidReg.proof_fork hW1 hP hc hr

/-- `join`, in the partial mode.  The handle is given up, and the part that the child ended with
arrives. -/
theorem CValidReg.join {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (hr : CValidReg L r (Q.assn.star F)) :
    CValidReg L (.join v r) ((handle v Q).star F) :=
  CValidReg.proof_join hW1 hr

/-- `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem CValidReg.detach {Q : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.tid)}
    {r : CTm T Γ l .reg} (he : ∀ γ, ∀ pq ∈ T.sem (Q.at γ), pq = emp) (hr : CValidReg L r F) :
    CValidReg L (.detach v r) ((handle v Q).star F) :=
  CValidReg.proof_detach hW1 he hr

/-- `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of the lock. -/
theorem CValidReg.newlock {R : FmlIn T Γ} {F : CAssn T Γ} {r : CTm T (.base T.lck :: Γ) l .reg}
    (hR : ∀ γ, Precise T.sem (R.at γ))
    (hr : CValidReg L.wk r ((lockA 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) :
    CValidReg L (.newlock R r) (R.assn.star F) :=
  CValidReg.proof_newlock hW1 hR hr

/-- `acquire`.  The fraction of the thread becomes a `held`, and the part of the lock arrives.  The
lockset of the `obs` gets the level of `R`. -/
theorem CValidReg.acquire {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidReg L r ((((obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA x hx hx' v R)).star F)) :
    CValidReg L (.acquire v r) (((obsA T Γ m O).star (lockA x hx hx' v R)).star F) :=
  CValidReg.proof_acquire hW1 hr

/-- `release`.  The part of `R` goes back, and the `held` becomes a fraction again.  The lockset of
the `obs` loses the level of `R`. -/
theorem CValidReg.release {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1}
    (hr : CValidReg L r (((obsA T Γ m (O.erase R.lv)).star (lockA x hx hx' v R)).star F)) :
    CValidReg L (.release v r)
      ((((obsA T Γ m O).star R.assn).star (heldA x hx hx' v R)).star F) :=
  CValidReg.proof_release hW1 hr

/-- `destroy`.  A thread that has the whole lock, not held, takes what is in it. -/
theorem CValidReg.destroy {R : FmlIn T Γ} {F : CAssn T Γ} {v : Tm S .pure Γ (.base T.lck)}
    {r : CTm T Γ l .reg} (hr : CValidReg L r (R.assn.star F)) :
    CValidReg L (.destroy v r) ((lockA 1 one_pos (le_refl 1) v R).star F) :=
  CValidReg.proof_destroy hW1 hr

end Rules

end Ref

end SSA
