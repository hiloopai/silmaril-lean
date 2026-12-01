module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay

/-! # Queries after a shared effectful request

Fixed-list reflection (`MultiQueryProofs.queries_reflect`,
`QueryReplayProofs.lists_reflect`) only uses validity to equate runs in
admissible choice models at separated environments, so it holds with
`ChoiceRuns` as its premise. A shared request head cancels from
`ChoiceRuns` at every reply. Each choice model stays fixed for the whole run.
Each reply is one outcome of that run, and the queries keyed on it are
answered by the same model.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQueryProofs

open LocallyNameless (AbortEquiv Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (leftChoice)
open MultiQueryProofs (pinAll)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Runs

variable {n : Nat} {β : BoundCtx (Ty α) n}

theorem choiceRuns_of_validAt {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A} (h : ValidAt pe d e) :
    ChoiceRuns pe d e :=
  fun _ htot ρ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ

theorem choiceRuns_of_abortEquiv {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) (h : AbortEquiv pe Γ₀ β t u A) :
    ChoiceRuns pe d e :=
  choiceRuns_of_validAt (validAt_of_abortEquiv d e h)

theorem pinAll_choiceTotal (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat} (f : Fin k → Φ)
    (c : Fin k → Code Φ) (v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (f i))) :
    ChoiceTotal pe (pinAll leftChoice f c v) :=
  fun g hg _ => MultiQueryProofs.pinAll_total (SumPayloadProofs.leftChoice_total hps) f c v g hg

end Runs

section Lists

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Distinct fixed queries reflect from equal runs in every admissible choice
model at separated environments. -/
theorem queries_reflect_runs (hps : PureSum (α := α) (Φ := Φ) pe) {k : Nat}
    (q : Fin k → Query Φ Δ) (hpure : ∀ i, IsPure pe (q i).op)
    (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) (hdist : Function.Injective q)
    {body body' : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ChoiceRuns pe (bindDerivation q d) (bindDerivation q d')) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q body') D := by
  refine MultiQueryProofs.bind_congr q
    (MultiQueryProofs.branch_reflect_sep d d' hb hb' (fun ρ' hsep => ?_))
  obtain ⟨ρ, v, rfl⟩ := MultiQueryProofs.answerEnv_surjective q ρ'
  have sepρ : Separated ρ := by
    have := MixedProofs.separated_pull _ (MultiQueryProofs.answerWeaken_injective q) hsep
    rwa [MultiQueryProofs.pull_answerEnv] at this
  let c : Fin k → Code Φ := fun i => encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ)
  have hinj : ∀ i j, (q i).op = (q j).op → c i = c j → i = j :=
    fun i j hf hc => hdist (MultiQueryProofs.query_eq_of_key (pe := pe) sepρ (q i) (q j) hf hc)
  let ch := pinAll leftChoice (fun i => (q i).op) c v
  have hv : ∀ i, (choiceModel pe ch).eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) = pure (v i) :=
    fun i => SumPayloadProofs.eval_choice_sum (hpure i) (hT i) _
      (MultiQueryProofs.pinAll_spec leftChoice (fun i => (q i).op) c v hinj i)
  have run := h ch (pinAll_choiceTotal hps _ c v) ρ sepρ
  rw [MultiQueryProofs.mrun_bind ρ q v hv d, MultiQueryProofs.mrun_bind ρ q v hv d'] at run
  exact ⟨ch, run⟩

/-- Two arbitrary lists of fixed queries reflect from equal runs in every
admissible choice model at separated environments. -/
theorem lists_reflect_runs (hps : PureSum (α := α) (Φ := Φ) pe) {k k' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + k)} {body' : Tm Empty Φ (n + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ChoiceRuns pe (bindDerivation q d) (bindDerivation q' d')) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q' body') D := by
  obtain ⟨m, K, σ, σ', hK, hσ, hσ', hcov⟩ := QueryReplayProofs.common_keys q q'
  have hpK : ∀ j, IsPure pe (K j).op := fun j => by
    rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact hpure i
    · rw [← hi]; exact hpure' i
  have hTK : ∀ j, ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) := fun j => by
    rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact hT i
    · rw [← hi]; exact hT' i
  let dt := d.rename (QueryReplayProofs.selectRen K q σ hσ)
  let dt' := d'.rename (QueryReplayProofs.selectRen K q' σ' hσ')
  have R : AbortEquiv pe Γ₀ Δ (bindQueries q body)
      (bindQueries K (body.rename (selectSlots K σ))) D :=
    .equiv (QueryReplayProofs.replay q K σ hσ hpure hpK d.toHasType)
  have R' : AbortEquiv pe Γ₀ Δ (bindQueries q' body')
      (bindQueries K (body'.rename (selectSlots K σ'))) D :=
    .equiv (QueryReplayProofs.replay q' K σ' hσ' hpure' hpK d'.toHasType)
  have runs : ChoiceRuns pe (bindDerivation K dt) (bindDerivation K dt') := fun ch htot ρ hρ =>
    ((choiceRuns_of_abortEquiv (bindDerivation q d) (bindDerivation K dt) R) ch htot ρ hρ).symm.trans
      ((h ch htot ρ hρ).trans
        ((choiceRuns_of_abortEquiv (bindDerivation q' d') (bindDerivation K dt') R') ch htot ρ hρ))
  have core := queries_reflect_runs hps K hpK hTK hK dt dt'
    (QueryReplayProofs.prodCalls_rename _ hb) (QueryReplayProofs.prodCalls_rename _ hb') runs
  exact R.trans (core.trans R'.symm)

end Lists

section Requests

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
/-- Equal runs after a common request agree at every reply. -/
theorem pending_cancel {X : Type} {f : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) f)}
    {k l : CVal α Φ (instrTrg (τ := Ty α) f) → CObs α Φ X}
    (h : (pending f x >>= k) = (pending f x >>= l)) (y : CVal α Φ (instrTrg (τ := Ty α) f)) :
    k y = l y := by
  apply Tagged.outcomes_injective
  ext ⟨r, w⟩
  rw [← MixedProofs.request_mem_reply (k := k) y, ← MixedProofs.request_mem_reply (k := l) y, h]

/-- In a choice model, an effectful request head runs its pending request
first. -/
theorem mrun_request {ch : Choice α Φ} {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k : Tm Empty Φ (n + 1)} {A : Ty α}
    (dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k A) (ρ : BoundEnv (CVal α Φ) Δ) :
    mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) dk) ρ =
      (pending g ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ) >>= fun y =>
        mrun (choiceModel pe ch) dk (ρ.snoc y)) := by
  change ((mrun _ a.derivation ρ >>= (choiceModel pe ch).eval g) >>= _) = _
  rw [SumPayloadProofs.mrun_symbol (pe := pe)]
  erw [pure_bind]
  rw [SumPayloadProofs.eval_choice_effectful hg]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {R : Ty α} (ρ : BoundEnv (CVal α Φ) (Δ.snoc R)) :
    ρ = BoundEnv.snoc (fun i => ρ i.succ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Head cancellation.** A shared effectful request head cancels: equal
runs in every admissible choice model give equal continuation runs in that
same model at every reply. -/
theorem head_cancel {g : Φ} (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    {k l : Tm Empty Φ (n + 1)} {A : Ty α}
    {dk : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k A}
    {dl : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) l A}
    (h : ChoiceRuns pe (.let₁ (.op (f := g) a.derivation) dk) (.let₁ (.op (f := g) a.derivation) dl)) :
    ChoiceRuns pe dk dl := by
  intro ch htot ρ' hsep
  have sepρ : Separated (MixedProofs.cpullEnv
      (BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) g)) ρ') := MixedProofs.separated_pull
    (BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) g)) (Fin.succ_injective _) hsep
  have run := h ch htot _ sepρ
  rw [mrun_request hg, mrun_request hg] at run
  rw [env_snoc_eta ρ']
  exact pending_cancel run (ρ' 0)

/-- Congruence under a shared request head. -/
theorem request_congr {g : Φ} (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k l : Tm Empty Φ (n + 1)}
    {A : Ty α} (h : AbortEquiv pe Γ₀ (Δ.snoc (instrTrg (τ := Ty α) g)) k l A) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) k) (.let₁ (.op g a.term) l) A :=
  .let₁ (Refinement.refl (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Δ _ _).toHasType) h

/-- **Reply-dependent queries.** Two programs sharing one effectful request
head, followed by possibly different lists of fixed declared-pure queries
whose arguments may mention the reply, and product-calling bodies, are
valid-equal only if natively equal. -/
theorem request_lists_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ}
    (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' : Nat}
    (q : Fin k → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (q' : Fin k' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + 1 + k)} {body' : Tm Empty Φ (n + 1 + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx _ q) body D) (d' : Derivation Φ Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (.let₁ (.op (f := g) a.derivation) (bindDerivation q d))
      (.let₁ (.op (f := g) a.derivation) (bindDerivation q' d'))) :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) (bindQueries q body))
      (.let₁ (.op g a.term) (bindQueries q' body')) D :=
  request_congr a (lists_reflect_runs hps q q' hpure hT hpure' hT' d d' hb hb'
    (head_cancel hg a (choiceRuns_of_validAt h)))

theorem request_lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ}
    (hg : ¬ IsPure pe g) (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' : Nat}
    (q : Fin k → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (q' : Fin k' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + 1 + k)} {body' : Tm Empty Φ (n + 1 + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx _ q) body D) (d' : Derivation Φ Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (.let₁ (.op g a.term) (bindQueries q body))
        (.let₁ (.op g a.term) (bindQueries q' body')) D ↔
      ValidAt pe (.let₁ (.op (f := g) a.derivation) (bindDerivation q d))
        (.let₁ (.op (f := g) a.derivation) (bindDerivation q' d')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    request_lists_reflect hps hg a q q' hpure hT hpure' hT' d d' hb hb'⟩

end Requests

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQueryProofs
