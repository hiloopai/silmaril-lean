module

public import Silmaril.SSA.OuterSoundness.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms

/-!
# Typed outer laws
Adaptation of Neel Krishnaswami's assembly in `Conc/EqPoolGoals.lean`
at the reference revision, using individual proofs on the pinned semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {Sg : Specs I}

theorem law_pin {Ty : CJudg T 𝓔 → Prop} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : Law 𝓔 Ax Ty L r r' P) :
    CLaw 𝓔 Ax Ty true L r r' P := by
  cases h with
  | inner h => exact h.thr
  | _ => rule_by_tag SSA.Ref.CLaw <;> assumption

theorem der_pin {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j := by
  induction h with
  | inner _ h => exact h
  | rule _ hs _ ih =>
    exact (CStep.toOn (R := fun _ => True) trivial (hs.mono (fun i hi => (ih i hi).toOn))).toCDer
  | law hl _ _ _ ihT ih ih' => exact .law (law_pin hl) ihT ih ih'

theorem law_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hIn : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax false)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P₁ : CAssn T Γ}
    {Ty : CJudg T 𝓔 → Prop} (hl : Law 𝓔 Ax Ty L s s' P₁)
    (ht : ∀ j, Ty j → j.Valid Es) (hv : CValidReg L s P₁) (hv' : CValidReg L s' P₁) :
    PoolEqAt s s' P₁ := by
  cases hl with
  | inner h => exact (sat_pool_iff hE hI hW1 hL).mp hIn (h.mono ht) hv hv'
  | forkFork P₁ Q₁ P₂ Q₂ c₁ c₂ r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := Silmaril.SSA.ThreadLaws.forkFork (T := T) (X := I.lab l) hE hW1 (P₁.at γ) (Q₁.at γ) (P₂.at γ) (Q₂.at γ) (c₁.den γ) (c₂.den γ)
      fun a b => r.den ((γ, T.tidN.of a), T.tidN.of b)
    have e1 : (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
        forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext a
      rw [CTm.den_fork, CTm.den_wk]
      rfl
    have e2 : (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))).den γ =
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
            r.den ((γ, T.tidN.of a), T.tidN.of b) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm.den_fork, CTm.den_wk]
      show forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
      congr 1
      funext a
      rw [CTm.den_ren, Model.renEnv_swap]
    rw [e1, e2]
    exact e
  | forkPast P Q c r h1 h2 => exact Silmaril.SSA.ThreadLaws.forkPast hE hI hW1 hL P Q c r h1 (ht _ h2).1 hv hv'
  | joinJoin v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_joinJoin (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_join] using e
  | detachFork v P Q c r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachFork (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (P.at γ) (Q.at γ) (c.den γ)
      fun b => r.den (γ, T.tidN.of b)
    have e1 : (CTm.detach v (.fork P Q c r)).den γ =
        detachT T (T.tidN.nm (I.val v γ))
          (forkT T (P.at γ) (Q.at γ) (c.den γ) fun b => r.den (γ, T.tidN.of b)) := by
      rw [CTm.den_detach, CTm.den_fork]
    have e2 : (CTm.fork P Q c (.detach v.wk r)).den γ =
        forkT T (P.at γ) (Q.at γ) (c.den γ) fun b =>
          detachT T (T.tidN.nm (I.val v γ)) (r.den (γ, T.tidN.of b)) := by
      rw [CTm.den_fork]
      congr 1
      congr 1
      funext b
      rw [CTm.den_detach, val_wk']
    rw [e1, e2]
    exact e
  | detachJoin v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachJoin (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_join, CTm.den_detach] using e
  | detachDetach v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachDetach (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (T.tidN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_detach] using e
  | detachNewlock v R r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachNewlock (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (R.at γ)
      fun ℓ => r.den (γ, T.lckN.of ℓ)
    have e1 : (CTm.detach v (.newlock R r)).den γ =
        detachT T (T.tidN.nm (I.val v γ))
          (newlockT T (R.at γ) fun ℓ => r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm.den_detach, CTm.den_newlock]
      rfl
    have e2 : (CTm.newlock R (.detach v.wk r)).den γ =
        newlockT T (R.at γ) fun ℓ =>
          detachT T (T.tidN.nm (I.val v γ)) (r.den (γ, T.lckN.of ℓ)) := by
      rw [CTm.den_newlock]
      congr 1
      funext ℓ
      rw [CTm.den_detach, val_wk']
    rw [e1, e2]
    exact e
  | detachAcquire v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachAcquire (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_acquire, CTm.den_detach] using e
  | detachRelease v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachRelease (T := T) (X := I.lab l) hLP (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_release, CTm.den_detach] using e
  | detachDestroy v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_detachDestroy (T := T) (X := I.lab l) (T.tidN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_destroy, CTm.den_detach] using e
  | newlockDestroy R r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_newlockDestroy (T := T) (X := I.lab l) hE hW1 (R.at γ) (s'.den γ)
    have e1 : (CTm.newlock R (.destroy (.var .z) s'.wk)).den γ =
        newlockT T (R.at γ) fun ℓ => destroyT T ℓ (s'.den γ) := by
      rw [CTm.den_newlock]
      congr 1
      funext ℓ
      have hn : T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))) = ℓ := by
        rw [val_var_z]
        exact T.lckN.nm_of ℓ
      rw [CTm.den_destroy, CTm.den_wk]
      show destroyT T (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: _))))
        (s'.den γ) = _
      rw [hn]
    rw [e1]
    exact e
  | acquireRelease R v r => exact poolLaw_acquireRelease hE hW1 R v _ hv hv'
  | acquireAcquire v w r =>
    refine poolEqAt_of hv hv' fun γ => ?_
    have e := poolLaw_acquireAcquire (T := T) (X := I.lab l) (T.lckN.nm (I.val v γ)) (T.lckN.nm (I.val w γ)) (r.den γ)
    simpa only [CTm.den_acquire] using e

end SSA.OuterSoundness.Proofs
