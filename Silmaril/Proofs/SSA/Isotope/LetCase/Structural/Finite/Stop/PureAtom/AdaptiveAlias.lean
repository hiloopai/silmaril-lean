module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Reuse

/-! # Payload-keyed queries that may reuse the prefix operator

- Distinct typed keys (`branch_runs_inl`): a branch query may use the prefix
  operator `f` with any key other than the weakened prefix key itself. At a
  separated branch environment the two keys have distinct codes, by
  `query_eq_of_key`, even though they may alias elsewhere. So overriding the
  prefix choice at its evaluated key leaves every branch answer unchanged.
  This is choice agreement at evaluated keys (`pin_agree_key`).
- Exact repeat (`alias_collapse`): a branch query whose key is literally the
  weakened prefix key is natively the known injection of the payload. This
  uses `letBeta` and `case_known`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAliasProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice)
open AdaptiveSumProofs (Avoids mrun_congr_avoid pin_agree pin_total bind_avoids prodCalls_avoids)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Keys

/-- Overriding the choice at one key changes no other evaluated key. -/
theorem pin_agree_key (ch : Choice α Φ) (f : Φ) (c₀ : Code Φ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) (g : Φ)
    (x : CVal α Φ (instrSrc (τ := Ty α) g)) (hk : ¬ (g = f ∧ encode x = c₀)) :
    (choiceModel pe (pinChoice ch f c₀ val)).eval g x = (choiceModel pe ch).eval g x := by
  have hpin : pinChoice ch f c₀ val g (encode x) = ch g (encode x) :=
    SumPayloadProofs.pinChoice_other _ _ _ _ hk
  simp only [choiceModel, hpin]

/-- A block avoiding the pinned key, at a separated environment, runs alike
in the original and the overridden model. -/
theorem bind_pin_agree {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {f : Φ} (hf : IsPure pe f) (hT : ¬ ProdTy (instrTrg (τ := Ty α) f))
    (key : Query Φ Γ) (hkey : key.op = f) {k : Nat} (q : Fin k → Query Φ Γ)
    (hq : ∀ i, q i ≠ key ∧ IsPure pe (q i).op) {b : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Γ q) b D) (hb : ProdCalls (α := α) pe b)
    (σ : BoundEnv (CVal α Φ) Γ) (sep : Separated σ)
    (val : CVal α Φ (instrTrg (τ := Ty α) f)) :
    mrun (choiceModel pe (pinChoice ch f
        (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) key.arg).eval σ)) val))
        (bindDerivation q d) σ =
      mrun (choiceModel pe ch) (bindDerivation q d) σ := by
  subst hkey
  let c₀ := encode ((Free.ofSymbol (Φ := Φ) (pe := pe) key.arg).eval σ)
  have hfun := SumPayloadProofs.choice_pure htot
  let v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op) := fun i =>
    (hfun _ (hq i).2).choose ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval σ)
  have hv : ∀ i, (choiceModel pe ch).eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval σ) = pure (v i) :=
    fun i => (hfun _ (hq i).2).choose_spec _
  have hv' : ∀ i, (choiceModel pe (pinChoice ch key.op c₀ val)).eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval σ) = pure (v i) := by
    intro i
    rw [pin_agree_key]
    · exact hv i
    · rintro ⟨hop, hc⟩
      exact (hq i).1 (MultiQueryProofs.query_eq_of_key (pe := pe) sep (q i) key hop hc)
  rw [MultiQueryProofs.mrun_bind σ q v hv' d, MultiQueryProofs.mrun_bind σ q v hv d]
  exact mrun_congr_avoid (fun g hg x => pin_agree ch key.op c₀ val g hg x) d
    (prodCalls_avoids hf hT b hb) _

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Δ : BoundCtx (Ty α) n} {R : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Δ.snoc R)) : ρ = BoundEnv.snoc (fun i => ρ i.succ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- **Payload override with keyed agreement.** The left branch queries may
use `f` with any key other than the weakened prefix key. -/
theorem branch_runs_inl (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {k k' : Nat}
    (ql : Fin k → Query Φ (Δ.snoc A)) (ql' : Fin k' → Query Φ (Δ.snoc A))
    (hql : ∀ i, ql i ≠ branchKey f arg A ∧ IsPure pe (ql i).op)
    (hql' : ∀ i, ql' i ≠ branchKey f arg A ∧ IsPure pe (ql' i).op)
    {bl : Tm Empty Φ (n + 1 + k)} {bl' : Tm Empty Φ (n + 1 + k')}
    {r r' : Tm Empty Φ (n + 1)}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    {dr : Derivation Φ Γ₀ (Δ.snoc B) r C} {dr' : Derivation Φ Γ₀ (Δ.snoc B) r' C}
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) dr)
      (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') dr')) :
    ChoiceRuns pe (bindDerivation ql dl) (bindDerivation ql' dl') := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  intro ch htot σ' sep
  let σ : BoundEnv (CVal α Φ) Δ := fun i => σ' i.succ
  let val := cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl (σ' 0))
  have hkeyσ : encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (branchKey f arg A).arg).eval σ') =
      encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) := by
    change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
      (arg.rename (BoundCtx.Renaming.succ Δ A))).eval σ') = _
    rw [MultiQueryProofs.eval_rename]
    rfl
  let ch' := pinChoice ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ)) val
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch') hf hnot
    ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) (SumPayloadProofs.pinChoice_self _ _ _ _)
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel pe ch')
    (SumPayloadProofs.choice_pure (pin_total htot _ _ _)) h σ
  rw [SumPayloadProofs.mrun_query_inl htrg arg _ _ σ pinned,
    SumPayloadProofs.mrun_query_inl htrg arg _ _ σ pinned, ← env_snoc_eta σ'] at run
  have left := bind_pin_agree htot hf hnot (branchKey f arg A) rfl ql hql dl hbl σ' sep val
  have right := bind_pin_agree htot hf hnot (branchKey f arg A) rfl ql' hql' dl' hbl' σ' sep val
  rw [hkeyσ] at left right
  exact left.symm.trans (run.trans right)

theorem branch_runs_inr (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {k k' : Nat}
    (qr : Fin k → Query Φ (Δ.snoc B)) (qr' : Fin k' → Query Φ (Δ.snoc B))
    (hqr : ∀ i, qr i ≠ branchKey f arg B ∧ IsPure pe (qr i).op)
    (hqr' : ∀ i, qr' i ≠ branchKey f arg B ∧ IsPure pe (qr' i).op)
    {br : Tm Empty Φ (n + 1 + k)} {br' : Tm Empty Φ (n + 1 + k')}
    {l l' : Tm Empty Φ (n + 1)}
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br')
    {dl : Derivation Φ Γ₀ (Δ.snoc A) l C} {dl' : Derivation Φ Γ₀ (Δ.snoc A) l' C}
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) dl (bindDerivation qr dr))
      (.case (opDerivation htrg arg.derivation) dl' (bindDerivation qr' dr'))) :
    ChoiceRuns pe (bindDerivation qr dr) (bindDerivation qr' dr') := by
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  intro ch htot σ' sep
  let σ : BoundEnv (CVal α Φ) Δ := fun i => σ' i.succ
  let val := cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr (σ' 0))
  have hkeyσ : encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (branchKey f arg B).arg).eval σ') =
      encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) := by
    change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
      (arg.rename (BoundCtx.Renaming.succ Δ B))).eval σ') = _
    rw [MultiQueryProofs.eval_rename]
    rfl
  let ch' := pinChoice ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ)) val
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch') hf hnot
    ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval σ) (SumPayloadProofs.pinChoice_self _ _ _ _)
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel pe ch')
    (SumPayloadProofs.choice_pure (pin_total htot _ _ _)) h σ
  rw [SumPayloadProofs.mrun_query_inr htrg arg _ _ σ pinned,
    SumPayloadProofs.mrun_query_inr htrg arg _ _ σ pinned, ← env_snoc_eta σ'] at run
  have left := bind_pin_agree htot hf hnot (branchKey f arg B) rfl qr hqr dr hbr σ' sep val
  have right := bind_pin_agree htot hf hnot (branchKey f arg B) rfl qr' hqr' dr' hbr' σ' sep val
  rw [hkeyσ] at left right
  exact left.symm.trans (run.trans right)

end Keys

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- **Distinct typed keys.** Branch queries may reuse the prefix operator
with any key other than the weakened prefix key; such programs are
valid-equal only if natively equal. -/
theorem sumCase_keys_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, ql i ≠ branchKey f arg A ∧ IsPure pe (ql i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, ql' i ≠ branchKey f arg A ∧ IsPure pe (ql' i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, qr i ≠ branchKey f arg B ∧ IsPure pe (qr i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, qr' i ≠ branchKey f arg B ∧ IsPure pe (qr' i).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
      (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr'))) :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
      (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C := by
  have left := ReplyQueryProofs.lists_reflect_runs hps ql ql' (fun i => (hql i).2.1)
    (fun i => (hql i).2.2) (fun i => (hql' i).2.1) (fun i => (hql' i).2.2) dl dl' hbl hbl'
    (branch_runs_inl hf htrg arg ql ql' (fun i => ⟨(hql i).1, (hql i).2.1⟩)
      (fun i => ⟨(hql' i).1, (hql' i).2.1⟩) dl dl' hbl hbl' h)
  have right := ReplyQueryProofs.lists_reflect_runs hps qr qr' (fun i => (hqr i).2.1)
    (fun i => (hqr i).2.2) (fun i => (hqr' i).2.1) (fun i => (hqr' i).2.2) dr dr' hbr hbr'
    (branch_runs_inr hf htrg arg qr qr' (fun i => ⟨(hqr i).1, (hqr i).2.1⟩)
      (fun i => ⟨(hqr' i).1, (hqr' i).2.1⟩) dr dr' hbr hbr' h)
  exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right

end Reflect

section Collapse

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {A B C : Ty α}

/-- **Exact repeat collapse.** Repeating a pure sum query at the head of its
own left branch is the known injection of the payload:
`case e of inl a ⇒ (y ← e; k) | inr b ⇒ r` is natively
`case e of inl a ⇒ k[y := inl a] | inr b ⇒ r`. -/
theorem alias_collapse {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {r : Tm Empty Φ (n + 1)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B))
    (tk : HasType Φ Γ₀ ((Δ.snoc A).snoc (.coprod A B)) k C) (tr : HasType Φ Γ₀ (Δ.snoc B) r C) :
    Equiv pe Γ₀ Δ (.case e (.let₁ (e.rename Fin.succ) k) r)
      (.case e (Tm.instantiate k (.inl (.bv 0))) r) C := by
  let S := Δ.snoc (.coprod A B)
  let W := BoundCtx.Renaming.succ Δ (.coprod A B)
  let ρk : Fin (n + 2) → Fin (n + 3) := Tm.up (Tm.up Fin.succ)
  let kx : Tm Empty Φ (n + 3) := k.rename ρk
  let rx : Tm Empty Φ (n + 2) := r.rename (Tm.up Fin.succ)
  have tkx : HasType Φ Γ₀ ((S.snoc A).snoc (.coprod A B)) kx C := tk.rename ((W.up A).up _)
  have trx : HasType Φ Γ₀ (S.snoc B) rx C := tr.rename (W.up B)
  have tbv1 : HasType Φ Γ₀ (S.snoc A) (.bv 1) (.coprod A B) := .bv
  have tm1 : HasType Φ Γ₀ (S.snoc A) (Tm.instantiate kx (.bv 1)) C := tkx.instantiate tbv1
  have tm0 : HasType Φ Γ₀ (S.snoc A) (.let₁ (.bv 1) kx) C := .let₁ tbv1 tkx
  have tslot : HasType Φ Γ₀ S (.bv 0) (.coprod A B) := .bv
  -- the program with the repeated query read from the bound slot
  have betaX := Equiv.letBeta (pureEff := pe) pe' te (HasType.case tslot tm0 trx)
  have instX : Tm.instantiate (.case (.bv 0) (.let₁ (.bv 1) kx) rx) e =
      .case e (.let₁ (e.rename Fin.succ) k) r := by
    unfold Tm.instantiate
    change Tm.case e (Tm.let₁ (Tm.lift e)
        (kx.bsubst (Tm.upSub (Tm.upSub (Fin.cases e Tm.bv)))))
      (rx.bsubst (Tm.upSub (Fin.cases e Tm.bv))) = _
    rw [Tm.bsubst_rename, Tm.bsubst_rename]
    congr 2
    · refine (Tm.bsubst_congr (fun i => ?_) k).trans (Tm.bsubst_id k)
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    · refine (Tm.bsubst_congr (fun i => ?_) r).trans (Tm.bsubst_id r)
      cases i using Fin.cases <;> rfl
  rw [instX] at betaX
  -- read the repeated query from the slot, then use the known injection
  have stepB := Equiv.letBeta (pureEff := pe) (Γ := Γ₀) .bv tbv1 tkx
  have known := SumProofs.case_known (pe := pe) tm1 trx
  have tm2 := tm1.bsubst SumProofs.knownInl_typed
  have tr2 := trx.bsubst SumProofs.knownInr_typed
  have betaY := Equiv.letBeta (pureEff := pe) pe' te (HasType.case tslot tm2 tr2)
  have instY : Tm.instantiate (.case (.bv 0) ((Tm.instantiate kx (.bv 1)).bsubst knownInl)
      (rx.bsubst knownInr)) e = .case e (Tm.instantiate k (.inl (.bv 0))) r := by
    unfold Tm.instantiate
    change Tm.case e (((kx.bsubst (Fin.cases (.bv 1) Tm.bv)).bsubst knownInl).bsubst
        (Tm.upSub (Fin.cases e Tm.bv))) ((rx.bsubst knownInr).bsubst (Tm.upSub (Fin.cases e Tm.bv))) = _
    rw [Tm.bsubst_comp, Tm.bsubst_comp, Tm.bsubst_rename, Tm.bsubst_comp, Tm.bsubst_rename]
    congr 1
    · refine Tm.bsubst_congr (fun i => ?_) k
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    · refine (Tm.bsubst_congr (fun i => ?_) r).trans (Tm.bsubst_id r)
      cases i using Fin.cases <;> rfl
  rw [instY] at betaY
  exact betaX.symm.trans ((Equiv.let₁ (.refl te)
    ((Equiv.case (.refl tslot) stepB (.refl trx)).trans known)).trans betaY)

end Collapse

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAliasProofs
