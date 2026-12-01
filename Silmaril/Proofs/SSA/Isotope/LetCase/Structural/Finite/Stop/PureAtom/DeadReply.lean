module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign

/-! # Dead contexts and spines that diverge after an empty reply

- `dead_collapse`: in a context without any environment of the separating
  model, any two typed terms are natively equal. The mixed reflection at an
  arbitrary bound context applies with a vacuous premise.
- `align_agree`: in one admissible choice model at one separated input, two
  request-first programs with pure tails issue the same requests. They do so
  until both end or until a shared request whose reply type is empty
  (`Spine.Agree`).
- `agree_reflect`: agreeing spines reflect. Shared heads cancel, a dead
  suffix collapses natively, and a common end uses the fixed-list
  reflection.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReplyProofs

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SpineAlignProofs (exists_separated_snoc pure_ne_pending leaf_pure)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Dead

/-- **Dead-context collapse.** Without any environment, typed terms are
natively equal. -/
theorem dead_collapse {n : Nat} {Γ : BoundCtx (Ty α) n}
    (hΓ : ∀ _ : BoundEnv (CVal α Φ) Γ, False) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) : AbortEquiv pe Γ₀ Γ t u A := by
  let : HasEff Φ RTag := restrictEff (α := α) pe
  have hres := ProdCallsProofs.restrict_isPure (α := α) (Φ := Φ) (pe := pe)
  exact ProdCallsProofs.abortEquiv_mono (p₁ := RTag.pure) (fun g hg => ((hres g).mp hg).1)
    (MixedProofs.abortEquiv_of_crun_general (fun g hg => ((hres g).mp hg).2) d e
      (fun ρ => (hΓ ρ).elim))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- A context either has a separated environment or no environment at all. -/
theorem separated_or_dead {n : Nat} (Γ : BoundCtx (Ty α) n) :
    (∃ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ) ∨ (∀ _ : BoundEnv (CVal α Φ) Γ, False) := by
  classical
  by_cases h : ∀ i, Nonempty (CVal α Φ (Γ.get i))
  · left
    let ρ : BoundEnv (CVal α Φ) Γ := fun i =>
      if hb : ∃ a, Γ.get i = .base a then
        cast (congrArg (CVal α Φ) hb.choose_spec).symm (Code.input i.val : Code Φ)
      else (h i).some
    have slot : ∀ i a (hi : Γ.get i = .base a),
        (cast (congrArg (CVal α Φ) hi) (ρ i) : Code Φ) = Code.input i.val := by
      intro i a hi
      have hb : ∃ a, Γ.get i = .base a := ⟨a, hi⟩
      simp [ρ, hb]
    refine ⟨ρ, fun i j a b hi hj heq => ?_⟩
    rw [slot i a hi, slot j b hj] at heq
    exact Fin.ext (Code.input.inj heq)
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact fun ρ => hi ⟨ρ i⟩

end Dead

section Align

variable {ch : Choice α Φ}

/-- A block of pure queries followed by a pure leaf returns at once. -/
theorem bind_pure (htot : ChoiceTotal pe ch) {n k : Nat} {Γ : BoundCtx (Ty α) n}
    (K : Fin k → Query Φ Γ) (hK : ∀ j, IsPure pe (K j).op) {b : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Γ K) b D) (hp : Pure pe b) (hc : ProdCalls (α := α) pe b)
    (ρ : BoundEnv (CVal α Φ) Γ) : ∃ v, mrun (choiceModel pe ch) (bindDerivation K d) ρ = pure v := by
  have hfun := SumPayloadProofs.choice_pure htot
  let v : (j : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (K j).op) := fun j =>
    (hfun _ (hK j)).choose ((Free.ofSymbol (Φ := Φ) (pe := pe) (K j).arg).eval ρ)
  obtain ⟨r, hr⟩ := leaf_pure (ch := ch) d hp hc (answerEnv ρ K v)
  exact ⟨r, (MultiQueryProofs.mrun_bind ρ K v (fun j => (hfun _ (hK j)).choose_spec _) d).trans hr⟩

/-- **Reachable alignment.** Equal runs of two request-first programs with
returning tails, in one admissible choice model at one separated input, make
their spines agree up to the end or the first empty reply. -/
theorem align_agree (htot : ChoiceTotal pe ch) : {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    (sp sp' : Spine Φ Δ) → sp.Effectful pe → sp'.Effectful pe →
    {t : Tm Empty Φ sp.size} → {t' : Tm Empty Φ sp'.size} → {D : Ty α} →
    (d : Derivation Φ Γ₀ sp.finalCtx t D) → (d' : Derivation Φ Γ₀ sp'.finalCtx t' D) →
    (∀ σ, ∃ v, mrun (choiceModel pe ch) d σ = pure v) →
    (∀ σ, ∃ v, mrun (choiceModel pe ch) d' σ = pure v) →
    (σ : BoundEnv (CVal α Φ) Δ) → Separated σ →
    mrun (choiceModel pe ch) (sp.requestsDerivation d) σ =
      mrun (choiceModel pe ch) (sp'.requestsDerivation d') σ → sp.Agree sp'
  | _, _, .done, .done, _, _, _, _, _, _, _, _, _, _, _, _ => .done
  | _, _, .done, .step _ a _, _, heff', _, _, _, d, d', hd, _, σ, _, heq => by
    obtain ⟨v, hv⟩ := hd σ
    change mrun _ d σ = mrun _ (.let₁ (.op a.derivation) _) σ at heq
    rw [hv, ReplyQueryProofs.mrun_request heff'.1] at heq
    exact absurd heq pure_ne_pending
  | _, _, .step _ a _, .done, heff, _, _, _, _, d, d', _, hd', σ, _, heq => by
    obtain ⟨v, hv⟩ := hd' σ
    change mrun _ (.let₁ (.op a.derivation) _) σ = mrun _ d' σ at heq
    rw [hv, ReplyQueryProofs.mrun_request heff.1] at heq
    exact absurd heq.symm pure_ne_pending
  | _, _, .step g a rest, .step g' a' rest', heff, heff', _, _, _, d, d', hd, hd', σ, sep, heq => by
    change mrun _ (.let₁ (.op (f := g) a.derivation) (rest.requestsDerivation d)) σ =
      mrun _ (.let₁ (.op (f := g') a'.derivation) (rest'.requestsDerivation d')) σ at heq
    rw [ReplyQueryProofs.mrun_request heff.1, ReplyQueryProofs.mrun_request heff'.1] at heq
    have mine := (MixedProofs.request_log_one (f := g)
      (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval σ)
      (k := fun y => mrun (choiceModel pe ch) (rest.requestsDerivation d) (σ.snoc y))
      (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval σ⟩)).mpr rfl
    rw [heq, MixedProofs.request_log_one] at mine
    obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
    subst hg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    by_cases hR : Nonempty (CVal α Φ (instrTrg (τ := Ty α) g))
    · obtain ⟨y, sepy⟩ := exists_separated_snoc sep hR
      exact .step (align_agree htot rest rest' heff.2 heff'.2 d d' hd hd' (σ.snoc y) sepy
        (ReplyQueryProofs.pending_cancel heq y))
    · exact .dead (not_nonempty_iff.mp hR)

end Align

section Reflect

/-- **Agreeing spines reflect.** Shared heads cancel, a suffix after an empty
reply collapses natively, and a common end uses fixed-list reflection. -/
theorem agree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {sp sp' : Spine Φ Δ} (hag : sp.Agree sp') : sp.Effectful pe →
    ∀ {k k' : Nat} (K : Fin k → Query Φ sp.finalCtx) (K' : Fin k' → Query Φ sp'.finalCtx),
    (∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op)) →
    (∀ j, IsPure pe (K' j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K' j).op)) →
    ∀ {b : Tm Empty Φ (sp.size + k)} {b' : Tm Empty Φ (sp'.size + k')} {D : Ty α}
      (d : Derivation Φ Γ₀ (answerCtx _ K) b D) (d' : Derivation Φ Γ₀ (answerCtx _ K') b' D),
      ProdCalls (α := α) pe b → ProdCalls (α := α) pe b' →
      ChoiceRuns pe (sp.requestsDerivation (bindDerivation K d))
        (sp'.requestsDerivation (bindDerivation K' d')) →
      AbortEquiv pe Γ₀ Δ (sp.requests (bindQueries K b)) (sp'.requests (bindQueries K' b')) D := by
  induction hag with
  | done =>
    intro _ _ _ K K' hK hK' _ _ _ d d' hb hb' h
    exact ReplyQueryProofs.lists_reflect_runs hps K K' (fun j => (hK j).1) (fun j => (hK j).2)
      (fun j => (hK' j).1) (fun j => (hK' j).2) d d' hb hb' h
  | @dead _ _ g a rest rest' empty =>
    intro _ _ _ K K' _ _ _ _ _ d d' _ _ _
    exact ReplyQueryProofs.request_congr a (dead_collapse (fun ρ => empty.false (ρ 0))
      (rest.requestsDerivation (bindDerivation K d)) (rest'.requestsDerivation (bindDerivation K' d')))
  | @step _ _ g a rest rest' _ ih =>
    intro heff _ _ K K' hK hK' _ _ _ d d' hb hb' h
    exact ReplyQueryProofs.request_congr a
      (ih heff.2 K K' hK hK' d d' hb hb' (ReplyQueryProofs.head_cancel heff.1 a h))

end Reflect

section Main

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The request-first replay of a schedule over its own duplicate-free list,
with the replayed body still a pure product-calling leaf. -/
private theorem own_normal {sp : Spine Φ Δ} (sch : Sched Φ sp)
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D) :
    ∃ (k : Nat) (K : Fin k → Query Φ sp.finalCtx) (sel : sch.Sel K),
      (∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op)) ∧
      AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body)
        (sp.requests (bindQueries K (body.rename (sch.slots K sel (SpineProofs.initSlots sp K))))) D := by
  obtain ⟨k, K, _, hcov, hmem⟩ := BlocksProofs.list_keys sch.allQueries
  let sel := SpineProofs.selOf sch K hcov
  have hK : ∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) :=
    fun j => hgood _ (hmem j)
  exact ⟨k, K, sel, hK, .equiv (SpineProofs.spine_normal sch (fun x hx => (hgood x hx).1) K sel
    (fun j => (hK j).1) d)⟩

/-- Valid-equal schedules with pure leaves agree up to the first empty reply,
at an input context with a separated environment. -/
theorem agree_of_validAt (hps : PureSum (α := α) (Φ := Φ) pe)
    (hΔ : ∃ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ) {sp sp' : Spine Φ Δ}
    (heff : sp.Effectful pe) (heff' : sp'.Effectful pe) (sch : Sched Φ sp) (sch' : Sched Φ sp')
    (hgood : ∀ x ∈ sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    (hgood' : ∀ x ∈ sch'.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hp : Pure pe body) (hc : ProdCalls (α := α) pe body)
    (hp' : Pure pe body') (hc' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')) : sp.Agree sp' := by
  obtain ⟨σ, sep⟩ := hΔ
  obtain ⟨k, K, sel, hK, E⟩ := own_normal sch hgood d
  obtain ⟨k', K', sel', hK', E'⟩ := own_normal sch' hgood' d'
  let dn := d.rename (SpineProofs.slotsRen sch K sel)
  let dn' := d'.rename (SpineProofs.slotsRen sch' K' sel')
  have valid : ValidAt pe (sp.requestsDerivation (bindDerivation K dn))
      (sp'.requestsDerivation (bindDerivation K' dn')) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (sch.derivation Δ (.id Δ) d) E.symm) h)
      (validAt_of_abortEquiv _ _ E')
  have htot : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
    fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
  exact align_agree htot sp sp' heff heff' (bindDerivation K dn) (bindDerivation K' dn')
    (bind_pure htot K (fun j => (hK j).1) dn (hp.rename _) (QueryReplayProofs.prodCalls_rename _ hc))
    (bind_pure htot K' (fun j => (hK' j).1) dn' (hp'.rename _)
      (QueryReplayProofs.prodCalls_rename _ hc'))
    σ sep (ReplyQueryProofs.choiceRuns_of_validAt valid _ htot σ sep)

/-- **Completeness across spines with dead replies.** Two schedules with pure
product-calling leaves over possibly different effectful spines are
valid-equal exactly when natively equal. No inhabitance hypothesis is made. -/
theorem spines_iff_dead (hps : PureSum (α := α) (Φ := Φ) pe) {sp sp' : Spine Φ Δ}
    (heff : sp.Effectful pe) (heff' : sp'.Effectful pe) (sch : Sched Φ sp) (sch' : Sched Φ sp')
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
  rcases separated_or_dead (Φ := Φ) Δ with hΔ | hdead
  · have hag := agree_of_validAt hps hΔ heff heff' sch sch' hgood hgood' d d' hp hc hp' hc' h
    obtain ⟨k, K, sel, hK, E⟩ := own_normal sch hgood d
    obtain ⟨k', K', sel', hK', E'⟩ := own_normal sch' hgood' d'
    let dn := d.rename (SpineProofs.slotsRen sch K sel)
    let dn' := d'.rename (SpineProofs.slotsRen sch' K' sel')
    have valid : ValidAt pe (sp.requestsDerivation (bindDerivation K dn))
        (sp'.requestsDerivation (bindDerivation K' dn')) :=
      Bool.BoolProofs.validAt_trans
        (Bool.BoolProofs.validAt_trans
          (validAt_of_abortEquiv _ (sch.derivation Δ (.id Δ) d) E.symm) h)
        (validAt_of_abortEquiv _ _ E')
    have core := agree_reflect hps hag heff K K' hK hK' dn dn'
      (QueryReplayProofs.prodCalls_rename _ hc) (QueryReplayProofs.prodCalls_rename _ hc')
      (ReplyQueryProofs.choiceRuns_of_validAt valid)
    exact E.trans (core.trans E'.symm)
  · exact dead_collapse hdead (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReplyProofs
