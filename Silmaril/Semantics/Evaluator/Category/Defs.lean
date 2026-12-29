module

public import Mathlib.Order.Defs.PartialOrder

/-!
# Statement evaluator category: objects and morphisms

A `StmtEval Stmt State Error Reason Result` packages a type of statements
together with the types of its state, errors, UB reasons and results, and a
deterministic evaluator function
`eval : Stmt → State → EvalOutcome State Error Reason Result`.

## Observation shape

`EvalOutcome State Error Reason Result` is the return type of a single
evaluation step, aligned with the three-way observation of the general
evaluator (#9792) and the outcome algebra (#9790):

* `.ok postState result` — successful completion with updated state and a
  result value.  Matches `StatefulOutcome.ok` from #9792 and the `Except.ok`
  branch of `MixedOutcome` from #9790.
* `.error err` — an explicit error (not UB).  Matches `StatefulOutcome.error`
  and the `Except.error (.inl e)` branch.
* `.ub reason` — undefined behaviour with a typed reason.  Matches
  `StatefulOutcome.ub` and the `Except.error (.inr r)` branch.  UB reasons
  record *why* UB happened; the flattening property treats all UB uniformly.

The stateless case uses `StmtEval Stmt Unit E Q R`: the unit-state bridge
discards the trivial post-state.  The separate `PureOutcome` type is owned
by #9792 (`Silmaril.Semantics.Evaluator.PureOutcome`); a formal bridge
(field-reordering constructors) is a follow-up once #9792 lands.

## Arrow structures (categorical morphisms)

**`TotalArrow`**: packages the four component maps and the strict commuting
square.  Forms a category with `id` and `comp`; left/right identity and
associativity hold by definitional equality.

**`PartialArrow`**: packages partial component maps (Kleisli over `Option`),
a total reason map, an explicit `flatReason`, and the commuting square at
defined pre-states.  `comp` uses Kleisli bind.  Left identity and
associativity hold.  Right identity holds when the identity's `flatReason`
matches the arrow's (see `PartialArrow.comp_id`).

**`LaxArrow`**: packages total component maps with a lax commuting square
(`.ub` refines anything).  Full category laws hold.

## Hom predicates

The `TotalHom`, `PartialHom` etc. predicates state the commuting condition
given externally supplied functions.  They are useful for existential
reasoning ("there exist maps such that …") and are retained alongside the
arrow structures.

## Stmt-varying morphisms

`StmtTotalHom`, `StmtPartialHom`, `CombinedTotalHom`, `CombinedPartialHom`
change the statement type.  Arrow structures for these are a follow-up.

## Deterministic vs. nondeterministic

The morphisms are stated for deterministic (function-valued) evaluators.
A nondeterministic lift replaces `eval` with `eval : Stmt → State →
Set (EvalOutcome ...)` and strengthens squares to subset inclusion.
See `SafetyOrd` from #9790 for the ND order.  Deferred.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator.Category

universe u v w x y

/-! ## Outcome types -/

/-- The result of evaluating a statement in a state.  The `Reason` parameter
carries a typed UB reason, aligned with #9792's `StatefulOutcome σ ε ρ Ty`
and #9790's `MixedOutcome Error Result Reason`. -/
inductive EvalOutcome (State : Type u) (Error : Type v) (Reason : Type y)
    (Result : Type w) where
  /-- Successful completion: an updated state and a result value. -/
  | ok (postState : State) (result : Result)
  /-- An explicit error (distinct from UB). -/
  | error (err : Error)
  /-- Undefined behaviour with a typed reason. -/
  | ub (reason : Reason)

/-! ## Outcome maps -/

namespace EvalOutcome

variable {S S' S'' : Type*} {E E' E'' : Type*} {Q Q' Q'' : Type*} {R R' R'' : Type*}

/-- Relabel every component totally. -/
def mapTotal (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') :
    EvalOutcome S E Q R → EvalOutcome S' E' Q' R'
  | .ok s r => .ok (fS s) (fR r)
  | .error e => .error (fE e)
  | .ub q => .ub (fQ q)

/-- Relabel every component partially.  Any `none` from a component map
collapses to `.ub flatReason`, performing **strict flattening**: input UB,
existing UB, and mapped-component UB are all UB in the target.  The
`flatReason` is the reason attributed to UB introduced by partial maps. -/
def mapPartial (fS : S → Option S') (fE : E → Option E') (fQ : Q → Q')
    (fR : R → Option R') (flatReason : Q') :
    EvalOutcome S E Q R → EvalOutcome S' E' Q' R'
  | .ok s r =>
    match fS s, fR r with
    | some s', some r' => .ok s' r'
    | _, _ => .ub flatReason
  | .error e =>
    match fE e with
    | some e' => .error e'
    | none => .ub flatReason
  | .ub q => .ub (fQ q)

@[simp] theorem mapTotal_ok (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R')
    (s : S) (r : R) :
    (EvalOutcome.ok s r : EvalOutcome S E Q R).mapTotal fS fE fQ fR = .ok (fS s) (fR r) := rfl

@[simp] theorem mapTotal_error (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R')
    (e : E) :
    (EvalOutcome.error e : EvalOutcome S E Q R).mapTotal fS fE fQ fR = .error (fE e) := rfl

@[simp] theorem mapTotal_ub (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R')
    (q : Q) :
    (EvalOutcome.ub q : EvalOutcome S E Q R).mapTotal fS fE fQ fR = .ub (fQ q) := rfl

@[simp] theorem mapTotal_id (o : EvalOutcome S E Q R) :
    o.mapTotal id id id id = o := by cases o <;> rfl

theorem mapTotal_comp (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R')
    (gS : S' → S'') (gE : E' → E'') (gQ : Q' → Q'') (gR : R' → R'')
    (o : EvalOutcome S E Q R) :
    (o.mapTotal fS fE fQ fR).mapTotal gS gE gQ gR =
      o.mapTotal (gS ∘ fS) (gE ∘ fE) (gQ ∘ fQ) (gR ∘ fR) := by
  cases o <;> rfl

theorem mapPartial_some (fQ : Q → Q) (hfQ : ∀ q, fQ q = q) (o : EvalOutcome S E Q R)
    (flatReason : Q) :
    o.mapPartial some some fQ some flatReason = o := by
  cases o <;> simp [mapPartial, hfQ]

theorem mapTotal_as_mapPartial (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R')
    (o : EvalOutcome S E Q R) (flatReason : Q') :
    o.mapTotal fS fE fQ fR = o.mapPartial (some ∘ fS) (some ∘ fE) fQ (some ∘ fR) flatReason := by
  cases o <;> simp [mapTotal, mapPartial]

/-- `mapPartial` with Kleisli-composed component maps equals sequential
`mapPartial` application, with the composed flat reason from the outer map. -/
theorem mapPartial_comp
    (fS : S → Option S') (fE : E → Option E') (fQ : Q → Q') (fR : R → Option R')
    (gS : S' → Option S'') (gE : E' → Option E'') (gQ : Q' → Q'') (gR : R' → Option R'')
    (flatReason : Q') (flatReason' : Q'')
    (o : EvalOutcome S E Q R) :
    (o.mapPartial fS fE fQ fR flatReason).mapPartial gS gE gQ gR flatReason' =
      o.mapPartial (fun s => (fS s).bind gS) (fun e => (fE e).bind gE)
        (gQ ∘ fQ) (fun r => (fR r).bind gR) flatReason' := by
  cases o with
  | ub q => simp [mapPartial]
  | error e => simp only [mapPartial]; cases fE e <;> rfl
  | ok s r => simp only [mapPartial]; cases fS s <;> cases fR r <;> simp [mapPartial, Option.bind]

end EvalOutcome

/-! ## Evaluator objects -/

/-- A statement evaluator: a deterministic function from statements and
pre-states to outcomes.  The types are part of the object.

For the stateless case, use `StmtEval Stmt Unit Error Reason Result`:
the unit pre-state is supplied, the trivial post-state discarded. -/
structure StmtEval (Stmt : Type u) (State : Type v) (Error : Type w) (Reason : Type y)
    (Result : Type x) where
  /-- Evaluate a statement in a pre-state. -/
  eval : Stmt → State → EvalOutcome State Error Reason Result

/-! ## Lax refinement -/

/-- A preorder on outcomes: `.ub _` refines everything (UB is the weakest
specification).  Otherwise outcomes are compared for equality.  This is the
deterministic refinement order: an implementation that returns UB where the
specification returns a defined outcome is a valid (but vacuous) refinement.

This is compatible with #9790's `SafetyOrd` restricted to singleton sets:
a singleton `.ub r` is below any singleton `.ok`/`.error` in the pointwise
safety order. -/
def EvalOutcome.Refines (a b : EvalOutcome S E Q R) : Prop :=
  (∃ q, a = .ub q) ∨ a = b

/-! ## Arrow structures (strict category) -/

variable {Stmt Stmt' Stmt'' : Type*} {S S' S'' S''' : Type*} {E E' E'' E''' : Type*}
  {Q Q' Q'' Q''' : Type*} {R R' R'' R''' : Type*}

/-- A total morphism arrow: packages the four component maps (State, Error,
Reason, Result) together with a strict commuting square.  Total arrows form
a category under function composition. -/
@[ext]
structure TotalArrow (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R') where
  /-- State map. -/
  fS : S → S'
  /-- Error map. -/
  fE : E → E'
  /-- Reason map (always total). -/
  fQ : Q → Q'
  /-- Result map. -/
  fR : R → R'
  /-- Strict commuting square. -/
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fQ fR = tgt.eval stmt (fS s)

/-- Identity total arrow. -/
def TotalArrow.id (e : StmtEval Stmt S E Q R) : TotalArrow e e where
  fS := _root_.id; fE := _root_.id; fQ := _root_.id; fR := _root_.id
  comm _ _ := by simp [EvalOutcome.mapTotal_id]

/-- Composition of total arrows (diagrammatic order: `f` then `g`). -/
def TotalArrow.comp (f : TotalArrow a b) (g : TotalArrow b c) : TotalArrow a c where
  fS := g.fS ∘ f.fS; fE := g.fE ∘ f.fE; fQ := g.fQ ∘ f.fQ; fR := g.fR ∘ f.fR
  comm stmt s := by rw [← EvalOutcome.mapTotal_comp, f.comm]; exact g.comm stmt (f.fS s)

/-- A UB-partial morphism arrow: packages partial component maps (Kleisli over
`Option`), a total reason map, an explicit `flatReason`, and the commuting
square at defined pre-states.  Partial arrows form a category under Kleisli
bind, with `some` as identity. -/
@[ext]
structure PartialArrow (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R') where
  /-- State map (partial: `none` = UB). -/
  fS : S → Option S'
  /-- Error map (partial: `none` = UB). -/
  fE : E → Option E'
  /-- Reason map (always total: reasons are metadata). -/
  fQ : Q → Q'
  /-- Result map (partial: `none` = UB). -/
  fR : R → Option R'
  /-- UB reason attributed to UB introduced by partial maps (strict flattening). -/
  flatReason : Q'
  /-- At a defined pre-state, the partial-mapped source outcome equals the
  target evaluation. -/
  comm : ∀ (stmt : Stmt) (s : S) (s' : S'), fS s = some s' →
    (src.eval stmt s).mapPartial fS fE fQ fR flatReason = tgt.eval stmt s'

/-- Identity partial arrow.  The `flatReason` is never used (since `some`
never returns `none`) but must be supplied. -/
def PartialArrow.id (e : StmtEval Stmt S E Q R) (flatReason : Q) : PartialArrow e e where
  fS := some; fE := some; fQ := _root_.id; fR := some; flatReason := flatReason
  comm stmt s s' hs := by
    have := Option.some.inj hs; subst this
    exact EvalOutcome.mapPartial_some _root_.id (fun _ => rfl) _ flatReason

/-- Composition of partial arrows (diagrammatic order: `f` then `g`).
Component maps compose by Kleisli bind; reason maps compose by function
composition; the flat reason of the outer arrow (`g`) dominates. -/
def PartialArrow.comp (f : PartialArrow a b) (g : PartialArrow b c) : PartialArrow a c where
  fS s := (f.fS s).bind g.fS
  fE e := (f.fE e).bind g.fE
  fQ := g.fQ ∘ f.fQ
  fR r := (f.fR r).bind g.fR
  flatReason := g.flatReason
  comm stmt s s'' hs := by
    obtain ⟨s', hfs, hgs⟩ := Option.bind_eq_some_iff.mp hs
    rw [← EvalOutcome.mapPartial_comp]
    rw [f.comm stmt s s' hfs, g.comm stmt s' s'' hgs]

/-- A lax morphism arrow: packages total component maps with a lax commuting
square where `.ub` refines anything.  Used for mixed-order reasoning: the
implementation may have UB where the specification does not.  Lax arrows form
a category under function composition. -/
@[ext]
structure LaxArrow (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R') where
  /-- State map. -/
  fS : S → S'
  /-- Error map. -/
  fE : E → E'
  /-- Reason map. -/
  fQ : Q → Q'
  /-- Result map. -/
  fR : R → R'
  /-- Lax commuting square: the mapped source outcome refines the target. -/
  comm : ∀ (stmt : Stmt) (s : S),
    ((src.eval stmt s).mapTotal fS fE fQ fR).Refines (tgt.eval stmt (fS s))

/-- Identity lax arrow. -/
def LaxArrow.id (e : StmtEval Stmt S E Q R) : LaxArrow e e where
  fS := _root_.id; fE := _root_.id; fQ := _root_.id; fR := _root_.id
  comm _ _ := .inr (by simp [EvalOutcome.mapTotal_id])

/-- Composition of lax arrows (diagrammatic order: `f` then `g`). -/
def LaxArrow.comp (f : LaxArrow a b) (g : LaxArrow b c) : LaxArrow a c where
  fS := g.fS ∘ f.fS; fE := g.fE ∘ f.fE; fQ := g.fQ ∘ f.fQ; fR := g.fR ∘ f.fR
  comm stmt s := by
    rw [← EvalOutcome.mapTotal_comp]
    rcases f.comm stmt s with ⟨q, hq⟩ | heq
    · rw [hq]; exact .inl ⟨g.fQ q, rfl⟩
    · rw [heq]; exact g.comm stmt (f.fS s)

/-- Every `TotalArrow` is a `LaxArrow` (equality implies refinement). -/
def TotalArrow.toLax (f : TotalArrow a b) : LaxArrow a b where
  fS := f.fS; fE := f.fE; fQ := f.fQ; fR := f.fR
  comm stmt s := .inr (f.comm stmt s)

/-- Every `TotalArrow` embeds as a `PartialArrow` via `some ∘ f`. -/
def TotalArrow.toPartial (f : TotalArrow a b) (flatReason : Q') : PartialArrow a b where
  fS := some ∘ f.fS; fE := some ∘ f.fE; fQ := f.fQ; fR := some ∘ f.fR
  flatReason := flatReason
  comm stmt s s' hs := by
    have := Option.some.inj hs; subst this
    rw [← EvalOutcome.mapTotal_as_mapPartial]; exact f.comm stmt s

/-! ## Hom predicates (for property statements) -/

/-- A total morphism predicate: given total functions on each type parameter,
the evaluator squares commute strictly. -/
structure TotalHom {Stmt : Type*} (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fQ fR = tgt.eval stmt (fS s)

/-- A UB-partial morphism predicate. -/
structure PartialHom {Stmt : Type*} (src : StmtEval Stmt S E Q R)
    (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → Option S') (fE : E → Option E') (fQ : Q → Q') (fR : R → Option R')
    (flatReason : Q') : Prop where
  comm : ∀ (stmt : Stmt) (s : S) (s' : S'), fS s = some s' →
    (src.eval stmt s).mapPartial fS fE fQ fR flatReason = tgt.eval stmt s'

/-! ## Stmt-varying morphisms -/

/-- A total Stmt morphism: the evaluators agree up to a statement translation. -/
structure StmtTotalHom (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt' S E Q R)
    (fStmt : Stmt → Stmt') : Prop where
  comm : ∀ (stmt : Stmt) (s : S), src.eval stmt s = tgt.eval (fStmt stmt) s

/-- A UB-partial Stmt morphism: `fStmt` may return `none` (= UB).  At defined
statements, the evaluators agree. -/
structure StmtPartialHom (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt' S E Q R)
    (fStmt : Stmt → Option Stmt') : Prop where
  comm : ∀ (stmt : Stmt) (stmt' : Stmt'), fStmt stmt = some stmt' →
    ∀ (s : S), src.eval stmt s = tgt.eval stmt' s

/-! ## Combined morphisms -/

/-- A morphism varying both Stmt and State/Error/Reason/Result, all total. -/
structure CombinedTotalHom
    (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt' S' E' Q' R')
    (fStmt : Stmt → Stmt') (fS : S → S') (fE : E → E') (fQ : Q → Q')
    (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fQ fR = tgt.eval (fStmt stmt) (fS s)

/-- A morphism varying everything, all UB-partial (except reasons, which are
mapped totally). -/
structure CombinedPartialHom
    (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt' S' E' Q' R')
    (fStmt : Stmt → Option Stmt') (fS : S → Option S') (fE : E → Option E')
    (fQ : Q → Q') (fR : R → Option R') (flatReason : Q') : Prop where
  comm : ∀ (stmt : Stmt) (stmt' : Stmt') (s : S) (s' : S'),
    fStmt stmt = some stmt' → fS s = some s' →
    (src.eval stmt s).mapPartial fS fE fQ fR flatReason = tgt.eval stmt' s'

/-! ## Lax square (predicate form) -/

/-- A lax square predicate: the mapped source outcome refines the target. -/
structure LaxSquare {Stmt : Type*}
    (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    ((src.eval stmt s).mapTotal fS fE fQ fR).Refines (tgt.eval stmt (fS s))

/-! ## Success-only subcases -/

/-- A success-only evaluator: `eval` always returns `.ok`. -/
structure SuccessOnly (e : StmtEval Stmt S E Q R) : Prop where
  always_ok : ∀ (stmt : Stmt) (s : S), ∃ s' r, e.eval stmt s = .ok s' r

end Silmaril.Semantics.Evaluator.Category
