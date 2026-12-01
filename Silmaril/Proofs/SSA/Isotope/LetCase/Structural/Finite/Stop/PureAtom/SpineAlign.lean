module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine

/-! # Aligning two request spines

The setting is two schedules over possibly different spines, whose bodies
are pure product-calling leaves. Fix one admissible choice model and one
separated input. Each schedule runs its pure block, which is answered at
once, and then either returns (`run_final`) or issues its next pending
request (`run_step`). Equal runs therefore force:
- the same shape, because a returned value has no error outcome while a
  pending request does;
- the same operator and argument value, by the error outcome of the pending
  request. Separated symbolic-key injectivity then gives the same symbolic
  argument.

The request head then cancels, and the next reply is chosen fresh so the
reply context stays separated. Choosing it needs the reply type to be
inhabited.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlignProofs

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Leaf

/-- A pure product-calling term returns at once in every admissible choice
model. -/
theorem leaf_pure {ch : Choice α Φ} {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n}
    {A : Ty α} (d : Derivation Φ Γ₀ β t A) :
    Pure pe t → ProdCalls (α := α) pe t → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∃ v, mrun (choiceModel pe ch) d ρ = pure v := by
  induction d with
  | @fv _ _ x _ _ => exact x.elim
  | bv => intro _ _ _; exact ⟨_, rfl⟩
  | unit => intro _ _ _; exact ⟨_, rfl⟩
  | @op _ _ f _ _ ih =>
    intro hp hc ρ
    cases hp with
    | op hf ha =>
      obtain ⟨va, hva⟩ := ih ha hc.2 ρ
      obtain ⟨V, hV, _⟩ := PureAtomProofs.pureValue_some _ (hc.1 hf)
        (fun _ p => Code.app f (pathTag p (encode va)))
      refine ⟨V, ?_⟩
      change (mrun _ _ ρ >>= (choiceModel pe ch).eval f) = _
      rw [hva]
      erw [pure_bind]
      exact SumPayloadProofs.eval_choice_prod hf (hc.1 hf) va hV
  | let₁ _ _ iha ihb =>
    intro hp hc ρ
    cases hp with
    | let₁ ha hb =>
      obtain ⟨va, hva⟩ := iha ha hc.1 ρ
      obtain ⟨vb, hvb⟩ := ihb hb hc.2 (ρ.snoc va)
      refine ⟨vb, ?_⟩
      change (mrun _ _ ρ >>= fun x => mrun _ _ (ρ.snoc x)) = _
      rw [hva]
      erw [pure_bind]
      exact hvb
  | pair _ _ iha ihb =>
    intro hp hc ρ
    cases hp with
    | pair ha hb =>
      obtain ⟨va, hva⟩ := iha ha hc.1 ρ
      obtain ⟨vb, hvb⟩ := ihb hb hc.2 ρ
      refine ⟨(va, vb), ?_⟩
      change (mrun _ _ ρ >>= fun x => mrun _ _ ρ >>= fun y => pure (x, y)) = _
      rw [hva]
      erw [pure_bind]
      rw [hvb]
      erw [pure_bind]
  | @let₂ _ _ _ _ A B _ _ _ iha ihb =>
    intro hp hc ρ
    cases hp with
    | let₂ ha hb =>
      obtain ⟨va, hva⟩ := iha ha hc.1 ρ
      obtain ⟨vb, hvb⟩ := ihb hb hc.2 ((ρ.snoc va.1).snoc va.2)
      refine ⟨vb, ?_⟩
      change (mrun _ _ ρ >>= fun (ab : CVal α Φ (.product A B)) =>
        mrun _ _ ((ρ.snoc ab.1).snoc ab.2)) = _
      rw [hva]
      erw [pure_bind]
      exact hvb
  | inl _ ih =>
    intro hp hc ρ
    cases hp with
    | inl ha =>
      obtain ⟨va, hva⟩ := ih ha hc ρ
      refine ⟨Sum.inl va, ?_⟩
      change (mrun _ _ ρ >>= fun x => pure (Sum.inl x)) = _
      rw [hva]
      erw [pure_bind]
  | inr _ ih =>
    intro hp hc ρ
    cases hp with
    | inr ha =>
      obtain ⟨va, hva⟩ := ih ha hc ρ
      refine ⟨Sum.inr va, ?_⟩
      change (mrun _ _ ρ >>= fun x => pure (Sum.inr x)) = _
      rw [hva]
      erw [pure_bind]
  | case dl dr _ ihe ihl ihr =>
    intro hp hc ρ
    cases hp with
    | case he hl hr =>
      obtain ⟨ve, hve⟩ := ihe he hc.1 ρ
      match ve, hve with
      | .inl a, hve =>
        obtain ⟨v, hv⟩ := ihl hl hc.2.1 (ρ.snoc a)
        exact ⟨v, (SumPayloadProofs.mrun_case_inl _ _ hve).trans hv⟩
      | .inr b, hve =>
        obtain ⟨v, hv⟩ := ihr hr hc.2.2 (ρ.snoc b)
        exact ⟨v, (SumPayloadProofs.mrun_case_inr _ _ hve).trans hv⟩
  | abort _ ih =>
    intro hp hc ρ
    cases hp with
    | abort ha =>
      obtain ⟨va, _⟩ := ih ha hc ρ
      exact nomatch va

end Leaf

section Envs

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem cpull_comp {n m k : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {γ : BoundCtx (Ty α) k} (W : BoundCtx.Renaming β δ) (V : BoundCtx.Renaming δ γ)
    (e : BoundEnv (CVal α Φ) γ) : cpullEnv (W.comp V) e = cpullEnv W (cpullEnv V e) := by
  funext i
  simp only [cpullEnv, cast_cast]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem cpull_up_snoc {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming β δ) (R : Ty α) (e : BoundEnv (CVal α Φ) δ) (y : CVal α Φ R) :
    cpullEnv (W.up R) (e.snoc y) = (cpullEnv W e).snoc y := by
  funext i
  cases i using Fin.cases with
  | zero => exact cast_eq _ _
  | succ i => rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- A separated environment extends by a reply of any inhabited type and stays
separated: an atom reply takes a code not yet used. -/
theorem exists_separated_snoc {n : Nat} {Δ : BoundCtx (Ty α) n} {σ : BoundEnv (CVal α Φ) Δ}
    (sep : Separated σ) {R : Ty α} (hR : Nonempty (CVal α Φ R)) :
    ∃ y : CVal α Φ R, Separated (σ.snoc y) := by
  classical
  by_cases hb : ∃ b, R = .base b
  · obtain ⟨b, rfl⟩ := hb
    let slotCode : Fin n → Code Φ := fun j =>
      if h : ∃ a, Δ.get j = .base a then cast (congrArg (CVal α Φ) h.choose_spec) (σ j)
      else Code.unit
    have hinf : Infinite (Code Φ) := Infinite.of_injective Code.input (fun _ _ h => Code.input.inj h)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image slotCode)
    have slot_eq : ∀ j a (hj : Δ.get j = .base a),
        (cast (congrArg (CVal α Φ) hj) (σ j) : Code Φ) = slotCode j := by
      intro j a hj
      have h : ∃ a, Δ.get j = .base a := ⟨a, hj⟩
      simp [slotCode, h]
    refine ⟨(c : CVal α Φ (.base b)), ?_⟩
    intro i j a a' hi hj heq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        apply hc
        have : (c : Code Φ) = cast (congrArg (CVal α Φ) hj) (σ j) :=
          (cast_eq _ _).symm.trans heq
        rw [this, slot_eq j a' hj]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        apply hc
        have : (c : Code Φ) = cast (congrArg (CVal α Φ) hi) (σ i) :=
          (cast_eq _ _).symm.trans heq.symm
        rw [this, slot_eq i a hi]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      | succ j => exact congrArg Fin.succ (sep i j a a' hi hj heq)
  · have hR' : isAtom R = false := by
      cases R with
      | base b => exact absurd ⟨b, rfl⟩ hb
      | _ => rfl
    exact ⟨hR.some, MixedProofs.separated_snoc hR' sep _⟩

end Envs

section Runs

variable {ch : Choice α Φ}

/-- A final block followed by a pure leaf returns at once. -/
theorem run_final (htot : ChoiceTotal pe ch) {n : Nat} {Δr : BoundCtx (Ty α) n} {k : Nat}
    (q : Fin k → Query Φ Δr) (hq : ∀ i, IsPure pe (q i).op) {m : Nat} {Γ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δr Γ) (ρ : BoundEnv (CVal α Φ) Γ) {body : Tm Empty Φ (m + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ ((Sched.final q).bodyCtx Γ W) body D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body) :
    ∃ v, mrun (choiceModel pe ch) ((Sched.final q).derivation Γ W d) ρ = pure v := by
  have hfun := SumPayloadProofs.choice_pure htot
  let v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) ((q i).rename W).op) := fun i =>
    (hfun _ (hq i)).choose ((Free.ofSymbol (Φ := Φ) (pe := pe) ((q i).rename W).arg).eval ρ)
  have hv : ∀ i, (choiceModel pe ch).eval ((q i).rename W).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) ((q i).rename W).arg).eval ρ) = pure (v i) :=
    fun i => (hfun _ (hq i)).choose_spec _
  obtain ⟨r, hr⟩ := leaf_pure (ch := ch) d hp hc (answerEnv ρ (fun i => (q i).rename W) v)
  exact ⟨r, (MultiQueryProofs.mrun_bind ρ (fun i => (q i).rename W) v hv d).trans hr⟩

/-- A block followed by a request issues that request, on its argument at
the reply environment, after the block's pure answers. -/
theorem run_step (htot : ChoiceTotal pe ch) {n : Nat} {Δr : BoundCtx (Ty α) n} {k : Nat}
    (q : Fin k → Query Φ Δr) (hq : ∀ i, IsPure pe (q i).op) {g : Φ} (hg : ¬ IsPure pe g)
    {a : Symbol Δr (instrSrc (τ := Ty α) g)} {rest : Spine Φ (Δr.snoc (instrTrg (τ := Ty α) g))}
    (next : Sched Φ rest) {m : Nat} {Γ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δr Γ) (ρ : BoundEnv (CVal α Φ) Γ)
    {body : Tm Empty Φ ((Sched.step (a := a) q next).bodySize m)} {D : Ty α}
    (d : Derivation Φ Γ₀ ((Sched.step (a := a) q next).bodyCtx Γ W) body D) :
    ∃ ρ₁ : BoundEnv (CVal α Φ) (answerCtx Γ (fun i => (q i).rename W)),
      cpullEnv (W.comp (answerWeaken Γ (fun i => (q i).rename W))) ρ₁ = cpullEnv W ρ ∧
      mrun (choiceModel pe ch) ((Sched.step (a := a) q next).derivation Γ W d) ρ =
        (pending g ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval (cpullEnv W ρ)) >>= fun y =>
          mrun (choiceModel pe ch) (next.derivation _
            ((W.comp (answerWeaken Γ (fun i => (q i).rename W))).up (instrTrg (τ := Ty α) g)) d)
            (ρ₁.snoc y)) := by
  have hfun := SumPayloadProofs.choice_pure htot
  let qW := fun i => (q i).rename W
  let v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (qW i).op) := fun i =>
    (hfun _ (hq i)).choose ((Free.ofSymbol (Φ := Φ) (pe := pe) (qW i).arg).eval ρ)
  have hv : ∀ i, (choiceModel pe ch).eval (qW i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (qW i).arg).eval ρ) = pure (v i) :=
    fun i => (hfun _ (hq i)).choose_spec _
  refine ⟨answerEnv ρ qW v, ?_, ?_⟩
  · rw [cpull_comp, MultiQueryProofs.pull_answerEnv]
  · refine (MultiQueryProofs.mrun_bind ρ qW v hv _).trans ?_
    refine (ReplyQueryProofs.mrun_request hg _ _ _).trans ?_
    rw [MultiQueryProofs.eval_rename, MultiQueryProofs.eval_rename,
      MultiQueryProofs.pull_answerEnv]

end Runs

section Align

variable {ch : Choice α Φ}

omit [HasEff Φ ε] in
/-- A returned value is never a pending request: only the request has an
error outcome with an empty log. -/
theorem pure_ne_pending {X : Type} {v : X} {f : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) f)}
    {k : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ X} :
    (pure v : CObs α Φ X) ≠ (pending f x >>= k) := by
  intro h
  have mine := (MixedProofs.request_log_one (f := f) (x := x) (k := k)
    (r := .error ⟨f, x⟩)).mpr rfl
  rw [← h] at mine
  cases (MixedProofs.mem_pure.mp mine).1

/-- **Run alignment.** In one admissible choice model, equal runs of two
schedules with pure leaves, at a shared separated reply environment, force
equal spines. -/
theorem align_runs (htot : ChoiceTotal pe ch) : {n : Nat} → {Δr : BoundCtx (Ty α) n} →
    {sp sp' : Spine Φ Δr} → (sch : Sched Φ sp) → (sch' : Sched Φ sp') →
    sp.ReplyInhabited → sp.Effectful pe → sp'.Effectful pe →
    (∀ x ∈ sch.allQueries, IsPure pe x.op) → (∀ x ∈ sch'.allQueries, IsPure pe x.op) →
    {m m' : Nat} → {Γ : BoundCtx (Ty α) m} → {Γ' : BoundCtx (Ty α) m'} →
    (W : BoundCtx.Renaming Δr Γ) → (W' : BoundCtx.Renaming Δr Γ') →
    (ρ : BoundEnv (CVal α Φ) Γ) → (ρ' : BoundEnv (CVal α Φ) Γ') →
    {body : Tm Empty Φ (sch.bodySize m)} → {body' : Tm Empty Φ (sch'.bodySize m')} → {D : Ty α} →
    (d : Derivation Φ Γ₀ (sch.bodyCtx Γ W) body D) →
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Γ' W') body' D) →
    Pure pe body → ProdCalls (α := α) pe body → Pure pe body' → ProdCalls (α := α) pe body' →
    cpullEnv W ρ = cpullEnv W' ρ' → Separated (cpullEnv W ρ) →
    mrun (choiceModel pe ch) (sch.derivation Γ W d) ρ =
      mrun (choiceModel pe ch) (sch'.derivation Γ' W' d') ρ' → sp = sp'
  | _, _, _, _, .final _, .final _ => by intros; rfl
  | _, _, _, _, .final q, .step q' next' => by
    intro _ _ heff' hq hq' _ _ _ _ W W' ρ ρ' _ _ _ d d' hp hc _ _ _ _ heq
    obtain ⟨v, hv⟩ := run_final htot q
      (fun i => hq ((q i).rename Spine.done.weaken) (List.mem_ofFn.mpr ⟨i, rfl⟩)) W ρ d hp hc
    obtain ⟨_, _, hrun⟩ := run_step htot q'
      (fun i => hq' _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) heff'.1 next' W' ρ' d'
    rw [hv, hrun] at heq
    exact absurd heq pure_ne_pending
  | _, _, _, _, .step q next, .final q' => by
    intro _ heff _ hq hq' _ _ _ _ W W' ρ ρ' _ _ _ d d' _ _ hp' hc' _ _ heq
    obtain ⟨v, hv⟩ := run_final htot q'
      (fun i => hq' ((q' i).rename Spine.done.weaken) (List.mem_ofFn.mpr ⟨i, rfl⟩)) W' ρ' d' hp' hc'
    obtain ⟨_, _, hrun⟩ := run_step htot q
      (fun i => hq _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) heff.1 next W ρ d
    rw [hv, hrun] at heq
    exact absurd heq.symm pure_ne_pending
  | _, _, _, _, .step (g := g) (a := a) q next, .step (g := g') (a := a') q' next' => by
    intro hinh heff heff' hq hq' _ _ _ _ W W' ρ ρ' _ _ _ d d' hp hc hp' hc' hσ sep heq
    obtain ⟨ρ₁, hρ₁, hrun⟩ := run_step htot q
      (fun i => hq _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) heff.1 next W ρ d
    obtain ⟨ρ₁', hρ₁', hrun'⟩ := run_step htot q'
      (fun i => hq' _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) heff'.1 next' W' ρ' d'
    rw [hrun, hrun'] at heq
    have mine := (MixedProofs.request_log_one (f := g)
      (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval (cpullEnv W ρ))
      (k := fun y => mrun (choiceModel pe ch) (next.derivation _ _ d) (ρ₁.snoc y))
      (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval (cpullEnv W ρ)⟩)).mpr rfl
    rw [heq, MixedProofs.request_log_one] at mine
    obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
    subst hg
    have hx' := eq_of_heq hx
    rw [hσ] at hx'
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) (hσ ▸ sep) hx'
    subst ha
    rw [hσ] at heq
    obtain ⟨y, sepy⟩ := exists_separated_snoc sep hinh.1
    have cont := ReplyQueryProofs.pending_cancel heq y
    have ih := align_runs htot next next' hinh.2 heff.2 heff'.2
      (fun x hx => hq x (List.mem_append_right _ hx)) (fun x hx => hq' x (List.mem_append_right _ hx))
      _ _ (ρ₁.snoc y) (ρ₁'.snoc y) d d' hp hc hp' hc'
      (by rw [cpull_up_snoc, cpull_up_snoc, hρ₁, hρ₁', hσ])
      (by rw [cpull_up_snoc, hρ₁]; exact sepy) cont
    rw [ih]

/-- **Spine alignment.** Two schedules with pure product-calling leaves, over
effectful spines whose first spine has inhabited replies, are valid-equal
only over equal spines, provided the input context has a separated
environment. -/
theorem spine_align (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (hinh : sp.ReplyInhabited) (heff : sp.Effectful pe) (heff' : sp'.Effectful pe)
    (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hq : ∀ x ∈ sch.allQueries, IsPure pe x.op) (hq' : ∀ x ∈ sch'.allQueries, IsPure pe x.op)
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')) : sp = sp' := by
  obtain ⟨ρ, sep⟩ := hΔ
  have htot : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
    fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ
  exact align_runs htot sch sch' hinh heff heff' hq hq' (.id Δ) (.id Δ) ρ ρ d d' hp hc hp' hc' rfl
    (MixedProofs.separated_pull _ (fun _ _ h => h) sep) run

/-- **Completeness across spines.** Two schedules with pure product-calling
leaves over possibly different effectful spines are valid-equal exactly when
natively equal, provided the input context has a separated environment and
the first spine's replies are inhabited. -/
theorem spines_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (hinh : sp.ReplyInhabited) (heff : sp.Effectful pe) (heff' : sp'.Effectful pe)
    (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    (hgood' : ∀ x ∈ sch'.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D ↔
      ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain rfl := spine_align hps hΔ hinh heff heff' sch sch'
    (fun x hx => (hgood x hx).1) (fun x hx => (hgood' x hx).1) d d' hp hc hp' hc' h
  exact SpineProofs.spine_reflect hps heff sch sch'
    (fun x hx => (List.mem_append.mp hx).elim (hgood x) (hgood' x)) d d' hc hc' h

end Align

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlignProofs
