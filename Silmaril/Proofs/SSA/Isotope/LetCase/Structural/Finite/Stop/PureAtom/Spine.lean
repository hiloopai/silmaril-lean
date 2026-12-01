module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks

/-! # Replay and reflection along a shared request spine

A schedule, under a substitution that is the identity on the reply slots,
is natively its spine of requests followed by one substitution of the body
(`core`). The induction pushes each block's substitution through the next
request and block, and its invariant holds at every intermediate actual
context. The request-first form over a list `K` reduces to the same
substitution along `Sched.slots` (`slots_subst`). Request heads then cancel
one by one in a single choice model (`spine_cancel`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open QueryReplayProofs (querySubst_slot querySubst_weaken querySubst_typed answerCtx_slot)
open BlocksProofs (upN upN_weaken upN_typed bind_bsubst)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section SpineLemmas

theorem requests_equiv : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    {t u : Tm Empty Φ sp.size} → {D : Ty α} → Equiv pe Γ₀ sp.finalCtx t u D →
      Equiv pe Γ₀ Δ (sp.requests t) (sp.requests u) D
  | _, _, .done, _, _, _, h => h
  | _, _, .step g a rest, _, _, _, h =>
    Equiv.let₁ (.refl (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ _ _ _).toHasType)
      (requests_equiv rest h)

theorem requests_congr : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    {t u : Tm Empty Φ sp.size} → {D : Ty α} → AbortEquiv pe Γ₀ sp.finalCtx t u D →
      AbortEquiv pe Γ₀ Δ (sp.requests t) (sp.requests u) D
  | _, _, .done, _, _, _, h => h
  | _, _, .step _ a rest, _, _, _, h => ReplyQueryProofs.request_congr a (requests_congr rest h)

/-- **Spine cancellation.** Every request head of a shared effectful spine
cancels, in the same choice model, at every sequence of replies. -/
theorem spine_cancel : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    sp.Effectful pe → {t u : Tm Empty Φ sp.size} → {D : Ty α} →
    {d : Derivation Φ Γ₀ sp.finalCtx t D} → {e : Derivation Φ Γ₀ sp.finalCtx u D} →
      ChoiceRuns pe (sp.requestsDerivation d) (sp.requestsDerivation e) → ChoiceRuns pe d e
  | _, _, .done, _, _, _, _, _, _, h => h
  | _, _, .step _ a rest, heff, _, _, _, _, _, h =>
    spine_cancel rest heff.2 (ReplyQueryProofs.head_cancel heff.1 a h)

end SpineLemmas

/-- The substitution a schedule leaves on its body. -/
@[expose] def schedSubst : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} →
    (sch : Sched Φ sp) → {m : Nat} → (Fin m → Tm Empty Φ n) →
      Fin (sch.bodySize m) → Tm Empty Φ sp.size
  | _, _, _, .final (k := k) q, _, θ => fun j => (upN θ k j).bsubst (querySubst q)
  | _, _, _, .step (k := k) q next, _, θ =>
      schedSubst next (Tm.upSub (fun j => (upN θ k j).bsubst (querySubst q)))

section Core

omit [HasEff Φ ε] in
private theorem blockSubst_weaken {n m k : Nat} {Δ : BoundCtx (Ty α) n} {Γ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Γ) (θ : Fin m → Tm Empty Φ n) (hθW : ∀ j, θ (W.toFun j) = .bv j)
    (q : Fin k → Query Φ Δ) (j : Fin n) :
    (upN θ k ((answerWeaken Γ (fun i => (q i).rename W)).toFun (W.toFun j))).bsubst
      (querySubst q) = .bv j := by
  rw [upN_weaken θ q (fun i => (q i).rename W), hθW]
  exact querySubst_weaken q j

omit [HasEff Φ ε] in
private theorem blockSubst_typed {n m k : Nat} {Δ : BoundCtx (Ty α) n} {Γ : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Δ Γ) {θ : Fin m → Tm Empty Φ n} (hθT : TypedSubst (Γ := Γ₀) Γ Δ θ)
    (q : Fin k → Query Φ Δ) :
    TypedSubst (Γ := Γ₀) (answerCtx Γ (fun i => (q i).rename W)) Δ
      (fun j => (upN θ k j).bsubst (querySubst q)) :=
  fun j => (upN_typed hθT q (fun i => (q i).rename W) (fun _ => rfl) j).bsubst (querySubst_typed q)

/-- **Spine replay.** Under a typed substitution that is the identity on the
reply slots, a schedule is natively its spine followed by the substituted
body. -/
theorem core : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} → (sch : Sched Φ sp) →
    (∀ x ∈ sch.allQueries, IsPure pe x.op) →
    {m : Nat} → (Γ : BoundCtx (Ty α) m) → (W : BoundCtx.Renaming Δ Γ) →
    (θ : Fin m → Tm Empty Φ n) → (∀ j, θ (W.toFun j) = .bv j) →
    TypedSubst (Γ := Γ₀) Γ Δ θ →
    {body : Tm Empty Φ (sch.bodySize m)} → {D : Ty α} →
    Derivation Φ Γ₀ (sch.bodyCtx Γ W) body D →
      Equiv pe Γ₀ Δ ((sch.term Γ W body).bsubst θ) (sp.requests (body.bsubst (schedSubst sch θ))) D
  | _, _, _, .final (k := k) q, hpure, _, Γ, W, θ, hθW, hθT, body, _, d => by
    have hq : ∀ i, IsPure pe (q i).op := fun i =>
      hpure ((q i).rename Spine.done.weaken) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change Equiv pe Γ₀ _ ((bindQueries (fun i => (q i).rename W) body).bsubst θ)
      (body.bsubst (fun j => (upN θ k j).bsubst (querySubst q))) _
    rw [bind_bsubst W θ hθW q body, ← Tm.bsubst_comp]
    exact QueryReplayProofs.bind_beta q hq
      (d.toHasType.bsubst (upN_typed hθT q (fun i => (q i).rename W) (fun _ => rfl)))
  | _, _, _, .step (k := k) (g := g) (a := a) (rest := rest) q next, hpure, m, Γ, W, θ, hθW, hθT,
      body, _, d => by
    have hq : ∀ i, IsPure pe (q i).op := fun i =>
      hpure ((q i).rename (Spine.step g a rest).weaken)
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hnext : ∀ x ∈ next.allQueries, IsPure pe x.op := fun x hx =>
      hpure x (List.mem_append_right _ hx)
    let qW := fun i => (q i).rename W
    let wk := answerWeaken Γ qW
    let θ₁ : Fin (m + k) → Tm Empty Φ _ := fun j => (upN θ k j).bsubst (querySubst q)
    let R := instrTrg (τ := Ty α) g
    let W' := (W.comp wk).up R
    have hθ₁W : ∀ j, θ₁ (wk.toFun (W.toFun j)) = .bv j := blockSubst_weaken W θ hθW q
    have hθ₁T := blockSubst_typed W hθT q
    have hθ'W : ∀ j, Tm.upSub θ₁ (W'.toFun j) = .bv j := by
      intro j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change Tm.lift (θ₁ (wk.toFun (W.toFun j))) = _
        rw [hθ₁W]
        rfl
    have ih := core next hnext _ W' (Tm.upSub θ₁) hθ'W (hθ₁T.up R) d
    have targ := (Derivation.op (f := g) ((a.rename W).rename wk).derivation :
      Derivation Φ Γ₀ (answerCtx Γ qW) _ _).toHasType
    have tX := (HasType.let₁ targ (next.derivation _ W' d).toHasType).bsubst
      (upN_typed hθT q qW (fun _ => rfl))
    have beta := QueryReplayProofs.bind_beta q hq tX
    rw [Tm.bsubst_comp] at beta
    have arg : (((a.rename W).rename wk).term : Tm Empty Φ (m + k)).bsubst θ₁ = a.term := by
      rw [Symbol.rename_term, Symbol.rename_term, Tm.rename_comp, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun j => hθ₁W j) _).trans (Tm.bsubst_id _)
    change Equiv pe Γ₀ _ ((bindQueries qW _).bsubst θ) _ _
    rw [bind_bsubst W θ hθW q]
    refine beta.trans ?_
    change Equiv pe Γ₀ _ (.let₁ (.op g ((((a.rename W).rename wk).term : Tm Empty Φ (m + k)).bsubst θ₁))
      ((next.term _ W' body).bsubst (Tm.upSub θ₁))) _ _
    rw [arg]
    exact Equiv.let₁ (.refl (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ _ _ _).toHasType) ih

end Core

section Slots

omit [HasEff Φ ε] in
theorem extend_subst {n m k M N : Nat} {Δr : BoundCtx (Ty α) n} {Ω : BoundCtx (Ty α) N}
    (w : BoundCtx.Renaming Δr Ω) (K : Fin M → Query Φ Ω) (θ : Fin m → Tm Empty Φ n)
    (acc : Fin m → Fin (N + M)) (hacc : ∀ x, querySubst K (acc x) = (θ x).rename w.toFun) :
    (q : Fin k → Query Φ Δr) → (σ : Fin k → Fin M) → (∀ i, K (σ i) = (q i).rename w) →
      ∀ j, ((upN θ k j).bsubst (querySubst q)).rename w.toFun =
        querySubst K (Sched.extendSlots acc (fun i => answerSlot N (σ i)) j) := by
  induction k with
  | zero =>
    intro q σ _ j
    exact (congrArg (Tm.rename w.toFun) (Tm.bsubst_id (θ j))).trans (hacc j).symm
  | succ k ih =>
    intro q σ hσ j
    cases j using Fin.cases with
    | zero =>
      change Tm.rename w.toFun (.op (q (Fin.last k)).op (q (Fin.last k)).arg.term) =
        querySubst K (answerSlot N (σ (Fin.last k)))
      rw [querySubst_slot, hσ]
      change Tm.op _ (Tm.rename w.toFun _) = Tm.op _ _
      rw [Query.rename, Symbol.rename_term]
    | succ j =>
      change Tm.rename w.toFun (Tm.bsubst (querySubst q) (Tm.rename Fin.succ _)) = _
      rw [Tm.bsubst_rename]
      exact ih (fun i : Fin k => q i.castSucc) (fun i => σ i.castSucc) (fun i => hσ i.castSucc) j

omit [HasEff Φ ε] in
theorem extend_typed {n m k M N : Nat} {Δr : BoundCtx (Ty α) n} {Ω : BoundCtx (Ty α) N}
    {Γ : BoundCtx (Ty α) m} (w : BoundCtx.Renaming Δr Ω) (W : BoundCtx.Renaming Δr Γ)
    (K : Fin M → Query Φ Ω) (acc : Fin m → Fin (N + M))
    (hacc : ∀ x, (answerCtx Ω K).get (acc x) = Γ.get x) :
    (q : Fin k → Query Φ Δr) → (σ : Fin k → Fin M) → (∀ i, K (σ i) = (q i).rename w) →
      ∀ j, (answerCtx Ω K).get (Sched.extendSlots acc (fun i => answerSlot N (σ i)) j) =
        (answerCtx Γ (fun i => (q i).rename W)).get j := by
  induction k with
  | zero => intro _ _ _ j; exact hacc j
  | succ k ih =>
    intro q σ hσ j
    cases j using Fin.cases with
    | zero =>
      change (answerCtx Ω K).get (answerSlot N (σ (Fin.last k))) = _
      rw [answerCtx_slot, hσ]
      rfl
    | succ j =>
      exact ih (fun i : Fin k => q i.castSucc) (fun i => σ i.castSucc) (fun i => hσ i.castSucc) j

omit [HasEff Φ ε] in
theorem slots_subst {M : Nat} : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} →
    (sch : Sched Φ sp) → (K : Fin M → Query Φ sp.finalCtx) → (sel : sch.Sel K) → {m : Nat} →
    (θ : Fin m → Tm Empty Φ n) → (acc : Fin m → Fin (sp.size + M)) →
    (∀ x, querySubst K (acc x) = (θ x).rename sp.weaken.toFun) →
      ∀ j, schedSubst sch θ j = querySubst K (sch.slots K sel acc j)
  | _, _, _, .final q, K, sel, _, θ, acc, hacc, j => by
    have := extend_subst (Spine.done).weaken K θ acc hacc q sel.1 sel.2 j
    rw [show (Spine.done (Φ := Φ) (Δ := _)).weaken.toFun = fun i => i from rfl, Tm.rename_id] at this
    exact this
  | _, _, _, .step (k := k) (g := g) (a := a) (rest := rest) q next, K, sel, _, θ, acc, hacc, j => by
    refine slots_subst next K sel.2 _ _ (fun x => ?_) j
    cases x using Fin.cases with
    | zero =>
      exact querySubst_weaken (Δ := rest.finalCtx) K _
    | succ y =>
      change querySubst K (Sched.extendSlots acc (fun i => answerSlot _ (sel.1.1 i)) y) =
        Tm.rename rest.weaken.toFun (Tm.rename Fin.succ _)
      rw [Tm.rename_comp]
      exact (extend_subst (Spine.step g a rest).weaken K θ acc hacc q sel.1.1 sel.1.2 y).symm

omit [HasEff Φ ε] in
theorem slots_typed {M : Nat} : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} →
    (sch : Sched Φ sp) → (K : Fin M → Query Φ sp.finalCtx) → (sel : sch.Sel K) → {m : Nat} →
    (Γ : BoundCtx (Ty α) m) → (W : BoundCtx.Renaming Δ Γ) → (acc : Fin m → Fin (sp.size + M)) →
    (∀ x, (answerCtx sp.finalCtx K).get (acc x) = Γ.get x) →
      ∀ j, (answerCtx sp.finalCtx K).get (sch.slots K sel acc j) = (sch.bodyCtx Γ W).get j
  | _, _, _, .final q, K, sel, _, Γ, W, acc, hacc, j =>
    extend_typed (Spine.done).weaken W K acc hacc q sel.1 sel.2 j
  | _, _, _, .step (g := g) (a := a) (rest := rest) q next, K, sel, _, Γ, W, acc, hacc, j => by
    refine slots_typed next K sel.2 _ _ _ (fun x => ?_) j
    cases x using Fin.cases with
    | zero =>
      exact ((answerWeaken rest.finalCtx K).typed _).trans (rest.weaken.typed 0)
    | succ y =>
      exact extend_typed (Spine.step g a rest).weaken W K acc hacc q sel.1.1 sel.1.2 y

/-- The initial slot map: the input context into the final answer context. -/
@[expose] def initSlots {M n : Nat} {Δ : BoundCtx (Ty α) n} (sp : Spine Φ Δ)
    (K : Fin M → Query Φ sp.finalCtx) : Fin n → Fin (sp.size + M) :=
  fun x => (answerWeaken sp.finalCtx K).toFun (sp.weaken.toFun x)

/-- The typed slot map from the body context into request-first form. -/
@[expose] def slotsRen {M n : Nat} {Δ : BoundCtx (Ty α) n} {sp : Spine Φ Δ} (sch : Sched Φ sp)
    (K : Fin M → Query Φ sp.finalCtx) (sel : sch.Sel K) :
    BoundCtx.Renaming (sch.bodyCtx Δ (.id Δ)) (answerCtx sp.finalCtx K) :=
  ⟨sch.slots K sel (initSlots sp K), slots_typed sch K sel Δ (.id Δ) _
    (fun x => ((answerWeaken sp.finalCtx K).typed _).trans (sp.weaken.typed x))⟩

end Slots

section Normal

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- **Spine normal form.** A schedule is natively its spine of requests
followed by any list `K` of the queries, located by `sel`, and the body
read along `sch.slots`. -/
theorem spine_normal {sp : Spine Φ Δ} (sch : Sched Φ sp) (hpure : ∀ x ∈ sch.allQueries, IsPure pe x.op)
    {M : Nat} (K : Fin M → Query Φ sp.finalCtx) (sel : sch.Sel K) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (sch.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D) :
    Equiv pe Γ₀ Δ (sch.term Δ (.id Δ) body)
      (sp.requests (bindQueries K (body.rename (sch.slots K sel (initSlots sp K))))) D := by
  have c := core sch hpure Δ (.id Δ) Tm.bv (fun _ => rfl) (fun _ => .bv) d
  rw [Tm.bsubst_id] at c
  have same : body.bsubst (schedSubst sch Tm.bv) =
      (body.rename (sch.slots K sel (initSlots sp K))).bsubst (querySubst K) := by
    rw [Tm.bsubst_rename]
    refine Tm.bsubst_congr (fun j => slots_subst sch K sel Tm.bv _ (fun x => ?_) j) body
    exact querySubst_weaken K _
  rw [same] at c
  exact c.trans (requests_equiv sp (QueryReplayProofs.bind_beta K hpK
    (d.toHasType.rename (slotsRen sch K sel)))).symm

/-- Locate every query of a schedule in a list covering them. -/
noncomputable def selOf {M : Nat} : {n : Nat} → {Δ : BoundCtx (Ty α) n} → {sp : Spine Φ Δ} →
    (sch : Sched Φ sp) → (K : Fin M → Query Φ sp.finalCtx) →
      (∀ x ∈ sch.allQueries, ∃ j, K j = x) → sch.Sel K
  | _, _, _, .final _, _, hcov =>
    ⟨fun i => (hcov _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).choose,
      fun i => (hcov _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).choose_spec⟩
  | _, _, _, .step _ next, K, hcov =>
    (⟨fun i => (hcov _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).choose,
      fun i => (hcov _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).choose_spec⟩,
      selOf next K (fun x hx => hcov x (List.mem_append_right _ hx)))

/-- **Spine reflection.** Two schedules over the same effectful request
spine, each with its own fixed query blocks (pure, non-product results) and a
product-calling body, are valid-equal only if natively equal. -/
theorem spine_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {sp : Spine Φ Δ}
    (heff : sp.Effectful pe) (sch sch' : Sched Φ sp)
    (hgood : ∀ x ∈ sch.allQueries ++ sch'.allQueries,
      IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d')) :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D := by
  obtain ⟨M, K, hK, hcov, hmem⟩ := BlocksProofs.list_keys (sch.allQueries ++ sch'.allQueries)
  let sel := selOf sch K (fun x hx => hcov x (List.mem_append_left _ hx))
  let sel' := selOf sch' K (fun x hx => hcov x (List.mem_append_right _ hx))
  have hpK : ∀ j, IsPure pe (K j).op := fun j => (hgood _ (hmem j)).1
  have hTK : ∀ j, ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) := fun j => (hgood _ (hmem j)).2
  have E : AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) _ D :=
    .equiv (spine_normal sch (fun x hx => (hgood x (List.mem_append_left _ hx)).1) K sel hpK d)
  have E' : AbortEquiv pe Γ₀ Δ (sch'.term Δ (.id Δ) body') _ D :=
    .equiv (spine_normal sch' (fun x hx => (hgood x (List.mem_append_right _ hx)).1) K sel' hpK d')
  let dn := d.rename (slotsRen sch K sel)
  let dn' := d'.rename (slotsRen sch' K sel')
  have valid : ValidAt pe (sp.requestsDerivation (bindDerivation K dn))
      (sp.requestsDerivation (bindDerivation K dn')) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (sch.derivation Δ (.id Δ) d) E.symm) h)
      (validAt_of_abortEquiv _ _ E')
  have runs := spine_cancel sp heff (ReplyQueryProofs.choiceRuns_of_validAt valid)
  have core := ReplyQueryProofs.lists_reflect_runs hps K K hpK hTK hpK hTK dn dn'
    (QueryReplayProofs.prodCalls_rename _ hb) (QueryReplayProofs.prodCalls_rename _ hb') runs
  exact E.trans ((requests_congr sp core).trans E'.symm)

theorem spine_iff (hps : PureSum (α := α) (Φ := Φ) pe) {sp : Spine Φ Δ}
    (heff : sp.Effectful pe) (sch sch' : Sched Φ sp)
    (hgood : ∀ x ∈ sch.allQueries ++ sch'.allQueries,
      IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op))
    {body : Tm Empty Φ (sch.bodySize n)} {body' : Tm Empty Φ (sch'.bodySize n)} {D : Ty α}
    (d : Derivation Φ Γ₀ (sch.bodyCtx Δ (.id Δ)) body D)
    (d' : Derivation Φ Γ₀ (sch'.bodyCtx Δ (.id Δ)) body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (sch.term Δ (.id Δ) body) (sch'.term Δ (.id Δ) body') D ↔
      ValidAt pe (sch.derivation Δ (.id Δ) d) (sch'.derivation Δ (.id Δ) d') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, spine_reflect hps heff sch sch' hgood d d' hb hb'⟩

end Normal

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineProofs
