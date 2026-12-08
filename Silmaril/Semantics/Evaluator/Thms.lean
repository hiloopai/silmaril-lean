module

public import Silmaril.Semantics.Evaluator.Defs
import Silmaril.Proofs.Semantics.Evaluator.Composition
import Silmaril.Proofs.Semantics.Evaluator.Embedding
import Silmaril.Proofs.Semantics.Evaluator.Stateless

/-!
# Laws for evaluator morphisms

## Total morphisms

* `TotalHom.id`: the identity functions form a morphism.
* `TotalHom.comp`: composition of total morphisms is a total morphism, by
  ordinary function composition on each component.

## UB-partial morphisms (Kleisli over Option)

* `PartialHom.id`: `some` on each component is the identity.
* `PartialHom.comp`: composition uses Kleisli bind on each component.
  Associativity and unit laws follow from `Option.bind_assoc` and
  `Option.some_bind`.

## Embeddings

* `TotalHom.toPartial`: `f ↦ some ∘ f` embeds total into partial.
* `TotalHom.toCombined`: a fixed-Stmt total hom embeds as a combined hom
  with `fStmt = id`.
* `StmtTotalHom.toPartial`: total Stmt maps embed into partial.
* `CombinedTotalHom.toPartial`: combined total embeds into combined partial.

## Stateless ↔ unit-state

* `stateless_unitState_roundtrip`: `StatelessEval.ofStmtEval ∘ StmtEval.ofStateless = id`.
* `unitState_stateless_roundtrip`: `StmtEval.ofStateless ∘ StatelessEval.ofStmtEval = id`.

The equivalence holds for the bridge functions. A `PartialHom` at `Unit` state
need not use `fS = some` (it could map `() ↦ none` for UB), so the
equivalence is not an unrestricted isomorphism of morphism categories.

## Lax refinement

* `LaxSquare.of_totalHom`: every `TotalHom` is a `LaxSquare` (equality ≤ refinement).
* `LaxSquare.ub_top`: an evaluator that always returns `.ub` laxly refines anything.

## Deterministic vs. nondeterministic

The morphisms above are stated for deterministic (function-valued) evaluators.
A nondeterministic lift replaces `eval : Stmt → State → EvalOutcome ...` with
`eval : Stmt → State → Set (EvalOutcome ...)` and strengthens the square to
subset inclusion. This is recorded as `NDStmtEval` and `NDLaxSquare` but
deferred to a future file when scope warrants.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator

variable {Stmt Stmt' Stmt'' : Type*} {S S' S'' : Type*} {E E' E'' : Type*} {R R' R'' : Type*}

/-! ## Total morphism laws -/

theorem TotalHom.id (e : StmtEval Stmt S E R) : TotalHom e e id id id :=
  ⟨fun _ _ => by simp [EvalOutcome.mapTotal_id]⟩

theorem TotalHom.comp {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'}
    {c : StmtEval Stmt S'' E'' R''}
    {fS : S → S'} {fE : E → E'} {fR : R → R'}
    {gS : S' → S''} {gE : E' → E''} {gR : R' → R''}
    (h₁ : TotalHom a b fS fE fR) (h₂ : TotalHom b c gS gE gR) :
    TotalHom a c (gS ∘ fS) (gE ∘ fE) (gR ∘ fR) :=
  Proofs.Evaluator.totalHom_comp h₁ h₂

/-! ## Partial morphism laws -/

theorem PartialHom.id (e : StmtEval Stmt S E R) : PartialHom e e some some some :=
  ⟨fun stmt s s' hs => by
    have := Option.some.inj hs; subst this
    exact EvalOutcome.mapPartial_some _⟩

theorem PartialHom.comp {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'}
    {c : StmtEval Stmt S'' E'' R''}
    {fS : S → Option S'} {fE : E → Option E'} {fR : R → Option R'}
    {gS : S' → Option S''} {gE : E' → Option E''} {gR : R' → Option R''}
    (h₁ : PartialHom a b fS fE fR) (h₂ : PartialHom b c gS gE gR) :
    PartialHom a c (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
      (fun r => (fR r).bind gR) :=
  Proofs.Evaluator.partialHom_comp h₁ h₂

/-! ## Embeddings -/

theorem TotalHom.toPartial {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'}
    {fS : S → S'} {fE : E → E'} {fR : R → R'}
    (h : TotalHom a b fS fE fR) :
    PartialHom a b (some ∘ fS) (some ∘ fE) (some ∘ fR) :=
  Proofs.Evaluator.totalHom_toPartial h

theorem TotalHom.toCombined {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'}
    {fS : S → S'} {fE : E → E'} {fR : R → R'}
    (h : TotalHom a b fS fE fR) :
    CombinedTotalHom a b id fS fE fR :=
  ⟨fun stmt s => h.comm stmt s⟩

theorem StmtTotalHom.toPartial
    {a : StmtEval Stmt S E R} {b : StmtEval Stmt' S E R}
    {fStmt : Stmt → Stmt'}
    (h : StmtTotalHom a b fStmt) :
    StmtPartialHom a b (some ∘ fStmt) :=
  ⟨fun stmt stmt' hs s => by
    have := Option.some.inj hs; subst this
    exact h.comm stmt s⟩

theorem CombinedTotalHom.toPartial
    {a : StmtEval Stmt S E R} {b : StmtEval Stmt' S' E' R'}
    {fStmt : Stmt → Stmt'} {fS : S → S'} {fE : E → E'} {fR : R → R'}
    (h : CombinedTotalHom a b fStmt fS fE fR) :
    CombinedPartialHom a b (some ∘ fStmt) (some ∘ fS) (some ∘ fE) (some ∘ fR) :=
  Proofs.Evaluator.combinedTotalHom_toPartial h

/-! ## Stateless ↔ unit-state -/

theorem stateless_unitState_roundtrip (e : StatelessEval Stmt E R) :
    StatelessEval.ofStmtEval (StmtEval.ofStateless e) = e :=
  Proofs.Evaluator.stateless_unitState_roundtrip e

theorem unitState_stateless_roundtrip (e : StmtEval Stmt Unit E R) :
    StmtEval.ofStateless (StatelessEval.ofStmtEval e) = e :=
  Proofs.Evaluator.unitState_stateless_roundtrip e

/-! ## Lax refinement -/

theorem LaxSquare.of_totalHom {a : StmtEval Stmt S E R} {b : StmtEval Stmt S' E' R'}
    {fS : S → S'} {fE : E → E'} {fR : R → R'}
    (h : TotalHom a b fS fE fR) : LaxSquare a b fS fE fR :=
  ⟨fun stmt s => Or.inr (h.comm stmt s)⟩

theorem LaxSquare.ub_top (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt S' E' R')
    (hub : ∀ stmt s, src.eval stmt s = .ub) (fS : S → S') (fE : E → E') (fR : R → R') :
    LaxSquare src tgt fS fE fR :=
  ⟨fun stmt s => Or.inl (by simp [hub stmt s, EvalOutcome.mapTotal])⟩

/-! ## Stmt-varying laws -/

theorem StmtTotalHom.id (e : StmtEval Stmt S E R) : StmtTotalHom e e id :=
  ⟨fun _ _ => rfl⟩

theorem StmtTotalHom.comp
    {a : StmtEval Stmt S E R} {b : StmtEval Stmt' S E R} {c : StmtEval Stmt'' S E R}
    {f : Stmt → Stmt'} {g : Stmt' → Stmt''}
    (h₁ : StmtTotalHom a b f) (h₂ : StmtTotalHom b c g) :
    StmtTotalHom a c (g ∘ f) :=
  ⟨fun stmt s => (h₁.comm stmt s).trans (h₂.comm (f stmt) s)⟩

theorem StmtPartialHom.id (e : StmtEval Stmt S E R) : StmtPartialHom e e some :=
  ⟨fun stmt stmt' hs s => by have := Option.some.inj hs; subst this; rfl⟩

end Silmaril.Semantics.Evaluator
