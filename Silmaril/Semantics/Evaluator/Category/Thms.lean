module

public import Silmaril.Semantics.Evaluator.Category.Defs
import Silmaril.Proofs.Semantics.Evaluator.Category.Composition
import Silmaril.Proofs.Semantics.Evaluator.Category.Embedding
import Silmaril.Proofs.Semantics.Evaluator.Category.Stateless

/-!
# Laws for evaluator category morphisms

## Total morphisms

* `TotalHom.id`: the identity functions form a morphism.
* `TotalHom.comp`: composition of total morphisms is a total morphism, by
  ordinary function composition on each component.

## UB-partial morphisms (Kleisli over Option)

* `PartialHom.id`: `some` on State/Error/Result, `id` on Reason, is the
  identity.
* `PartialHom.comp`: composition uses Kleisli bind on each partial component,
  ordinary composition on reasons.  The flat reason of the outer morphism
  dominates.

## Embeddings

* `TotalHom.toPartial`: `f ↦ some ∘ f` embeds total into partial.
* `TotalHom.toCombined`: a fixed-Stmt total hom embeds as a combined hom
  with `fStmt = id`.
* `StmtTotalHom.toPartial`: total Stmt maps embed into partial.
* `CombinedTotalHom.toPartial`: combined total embeds into combined partial.

## Stateless ↔ unit-state

* `stateless_unitState_roundtrip`: `StatelessEval.ofStmtEval ∘ StmtEval.ofStateless = id`.
* `unitState_stateless_roundtrip`: `StmtEval.ofStateless ∘ StatelessEval.ofStmtEval = id`.

The equivalence holds for the bridge functions.  A `PartialHom` at `Unit`
state need not use `fS = some` (it could map `() ↦ none` for UB), so the
equivalence is not an unrestricted isomorphism of morphism categories.

## Lax refinement

* `LaxSquare.of_totalHom`: every `TotalHom` is a `LaxSquare` (equality
  implies refinement).
* `LaxSquare.ub_top`: an evaluator that always returns `.ub` laxly refines
  anything.

## Deterministic vs. nondeterministic

The morphisms above are stated for deterministic (function-valued) evaluators.
A nondeterministic lift replaces `eval : Stmt → State → EvalOutcome ...` with
`eval : Stmt → State → Set (EvalOutcome ...)` and strengthens the square to
subset inclusion.  For the ND order, see `SafetyOrd` from #9790.  The ND
evaluator category is deferred to a future file.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator.Category

variable {Stmt Stmt' Stmt'' : Type*} {S S' S'' : Type*} {E E' E'' : Type*}
  {Q Q' Q'' : Type*} {R R' R'' : Type*}

/-! ## Total morphism laws -/

theorem TotalHom.id (e : StmtEval Stmt S E Q R) : TotalHom e e id id id id :=
  ⟨fun _ _ => by simp [EvalOutcome.mapTotal_id]⟩

theorem TotalHom.comp {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    {gS : S' → S''} {gE : E' → E''} {gQ : Q' → Q''} {gR : R' → R''}
    (h₁ : TotalHom a b fS fE fQ fR) (h₂ : TotalHom b c gS gE gQ gR) :
    TotalHom a c (gS ∘ fS) (gE ∘ fE) (gQ ∘ fQ) (gR ∘ fR) :=
  Proofs.totalHom_comp h₁ h₂

/-! ## Partial morphism laws -/

theorem PartialHom.id (e : StmtEval Stmt S E Q R) (flatReason : Q) :
    PartialHom e e some some id some flatReason :=
  ⟨fun stmt s s' hs => by
    have := Option.some.inj hs; subst this
    exact EvalOutcome.mapPartial_some id (fun _ => rfl) _ flatReason⟩

theorem PartialHom.comp {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {c : StmtEval Stmt S'' E'' Q'' R''}
    {fS : S → Option S'} {fE : E → Option E'} {fQ : Q → Q'} {fR : R → Option R'}
    {gS : S' → Option S''} {gE : E' → Option E''} {gQ : Q' → Q''} {gR : R' → Option R''}
    {flatReason : Q'} {flatReason' : Q''}
    (h₁ : PartialHom a b fS fE fQ fR flatReason)
    (h₂ : PartialHom b c gS gE gQ gR flatReason') :
    PartialHom a c (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
      (gQ ∘ fQ) (fun r => (fR r).bind gR) flatReason' :=
  Proofs.partialHom_comp h₁ h₂

/-! ## Embeddings -/

theorem TotalHom.toPartial {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) (flatReason : Q') :
    PartialHom a b (some ∘ fS) (some ∘ fE) fQ (some ∘ fR) flatReason :=
  Proofs.totalHom_toPartial h flatReason

theorem TotalHom.toCombined {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) :
    CombinedTotalHom a b id fS fE fQ fR :=
  ⟨fun stmt s => h.comm stmt s⟩

theorem StmtTotalHom.toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S E Q R}
    {fStmt : Stmt → Stmt'}
    (h : StmtTotalHom a b fStmt) :
    StmtPartialHom a b (some ∘ fStmt) :=
  ⟨fun stmt stmt' hs s => by
    have := Option.some.inj hs; subst this
    exact h.comm stmt s⟩

theorem CombinedTotalHom.toPartial
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S' E' Q' R'}
    {fStmt : Stmt → Stmt'} {fS : S → S'} {fE : E → E'} {fQ : Q → Q'}
    {fR : R → R'}
    (h : CombinedTotalHom a b fStmt fS fE fQ fR) (flatReason : Q') :
    CombinedPartialHom a b (some ∘ fStmt) (some ∘ fS) (some ∘ fE) fQ
      (some ∘ fR) flatReason :=
  Proofs.combinedTotalHom_toPartial h flatReason

/-! ## Stateless ↔ unit-state -/

theorem stateless_unitState_roundtrip (e : StatelessEval Stmt E Q R) :
    StatelessEval.ofStmtEval (StmtEval.ofStateless e) = e :=
  Proofs.stateless_unitState_roundtrip e

theorem unitState_stateless_roundtrip (e : StmtEval Stmt Unit E Q R) :
    StmtEval.ofStateless (StatelessEval.ofStmtEval e) = e :=
  Proofs.unitState_stateless_roundtrip e

/-! ## Lax refinement -/

theorem LaxSquare.of_totalHom {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt S' E' Q' R'}
    {fS : S → S'} {fE : E → E'} {fQ : Q → Q'} {fR : R → R'}
    (h : TotalHom a b fS fE fQ fR) : LaxSquare a b fS fE fQ fR :=
  ⟨fun stmt s => Or.inr (h.comm stmt s)⟩

theorem LaxSquare.ub_top (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (hub : ∀ stmt s, ∃ q, src.eval stmt s = .ub q)
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') :
    LaxSquare src tgt fS fE fQ fR :=
  ⟨fun stmt s => by
    obtain ⟨q, hq⟩ := hub stmt s
    exact Or.inl ⟨fQ q, by simp [hq, EvalOutcome.mapTotal]⟩⟩

/-! ## Stmt-varying laws -/

theorem StmtTotalHom.id (e : StmtEval Stmt S E Q R) : StmtTotalHom e e id :=
  ⟨fun _ _ => rfl⟩

theorem StmtTotalHom.comp
    {a : StmtEval Stmt S E Q R} {b : StmtEval Stmt' S E Q R}
    {c : StmtEval Stmt'' S E Q R}
    {f : Stmt → Stmt'} {g : Stmt' → Stmt''}
    (h₁ : StmtTotalHom a b f) (h₂ : StmtTotalHom b c g) :
    StmtTotalHom a c (g ∘ f) :=
  ⟨fun stmt s => (h₁.comm stmt s).trans (h₂.comm (f stmt) s)⟩

theorem StmtPartialHom.id (e : StmtEval Stmt S E Q R) : StmtPartialHom e e some :=
  ⟨fun stmt stmt' hs s => by have := Option.some.inj hs; subst this; rfl⟩

end Silmaril.Semantics.Evaluator.Category
