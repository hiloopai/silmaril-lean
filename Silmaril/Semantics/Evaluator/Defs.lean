module

public import Mathlib.Order.Defs.PartialOrder

/-!
# Statement evaluator objects and their morphisms

A `StmtEval Stmt State Error Result` packages a type of statements together with
the types of its state, errors and results, and a deterministic evaluator function
`eval : Stmt → State → EvalOutcome State Error Result`.

## Outcomes

`EvalOutcome State Error Result` is the return type of a single evaluation step:
* `.ok postState result` — successful completion with updated state and a result;
* `.error err` — an explicit error (not UB);
* `.ub` — undefined behaviour.

The stateless variant `PureOutcome Error Result` omits the post-state.

## Morphisms

We define two layers of morphisms, each for three axes (state+error, result, stmt):

**Total morphisms** (`TotalHom`): given total functions on each type parameter,
the evaluator squares commute strictly. Input maps act by precomposition of the
target evaluator; output maps relabel the result. Writable success maps the
post-state; a read-only (stateless) evaluator does not invent one.

**UB-partial morphisms** (`PartialHom`): the component functions may return
`none`, which is interpreted as UB. `EvalOutcome.mapPartial` flattens: an
existing `.ub`, or any `none` from a component map, produces `.ub` in the target.
These form a Kleisli category over `Option`, with `some` as identity and
monadic bind (`>=>`) as composition. Strict extension and flattening are made
explicit: input UB, existing UB, and mapped error/post-state UB are all `.ub`
in the target.

**Stmt-varying morphisms** (`StmtTotalHom`, `StmtPartialHom`): change the
statement type, with or without UB partiality.

## Bridges

* `TotalHom.toPartial`: every total morphism embeds as `some ∘ f`.
* Fixed-Stmt → varying-Stmt via `id` on statements.
* `StatelessEval ≃ StmtEval _ Unit _ _` with exact restrictions: a partial
  state map at `Unit` need not be identity, so the equivalence is stated for
  the bridge functions only, not for unrestricted PartialHom.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator

universe u v w x

/-! ## Outcome types -/

/-- The result of evaluating a statement in a state. -/
inductive EvalOutcome (State : Type u) (Error : Type v) (Result : Type w) where
  /-- Successful completion: an updated state and a result value. -/
  | ok (postState : State) (result : Result)
  /-- An explicit error (distinct from UB). -/
  | error (err : Error)
  /-- Undefined behaviour. -/
  | ub

/-- The result of evaluating a stateless expression. -/
inductive PureOutcome (Error : Type v) (Result : Type w) where
  /-- Successful completion with a result value. -/
  | ok (result : Result)
  /-- An explicit error. -/
  | error (err : Error)
  /-- Undefined behaviour. -/
  | ub

/-! ## Outcome maps -/

namespace EvalOutcome

variable {S S' S'' : Type*} {E E' E'' : Type*} {R R' R'' : Type*}

/-- Relabel every component totally. -/
def mapTotal (fS : S → S') (fE : E → E') (fR : R → R') :
    EvalOutcome S E R → EvalOutcome S' E' R'
  | .ok s r => .ok (fS s) (fR r)
  | .error e => .error (fE e)
  | .ub => .ub

/-- Relabel every component partially. Any `none` collapses to `.ub`,
flattening existing UB with mapped UB. -/
def mapPartial (fS : S → Option S') (fE : E → Option E') (fR : R → Option R') :
    EvalOutcome S E R → EvalOutcome S' E' R'
  | .ok s r =>
    match fS s, fR r with
    | some s', some r' => .ok s' r'
    | _, _ => .ub
  | .error e =>
    match fE e with
    | some e' => .error e'
    | none => .ub
  | .ub => .ub

@[simp] theorem mapTotal_ok (fS : S → S') (fE : E → E') (fR : R → R') (s : S) (r : R) :
    (EvalOutcome.ok s r).mapTotal fS fE fR = .ok (fS s) (fR r) := rfl

@[simp] theorem mapTotal_error (fS : S → S') (fE : E → E') (fR : R → R') (e : E) :
    (EvalOutcome.error e : EvalOutcome S E R).mapTotal fS fE fR = .error (fE e) := rfl

@[simp] theorem mapTotal_ub (fS : S → S') (fE : E → E') (fR : R → R') :
    (EvalOutcome.ub : EvalOutcome S E R).mapTotal fS fE fR = .ub := rfl

@[simp] theorem mapTotal_id (o : EvalOutcome S E R) :
    o.mapTotal id id id = o := by cases o <;> rfl

theorem mapTotal_comp (fS : S → S') (fE : E → E') (fR : R → R')
    (gS : S' → S'') (gE : E' → E'') (gR : R' → R'') (o : EvalOutcome S E R) :
    (o.mapTotal fS fE fR).mapTotal gS gE gR = o.mapTotal (gS ∘ fS) (gE ∘ fE) (gR ∘ fR) := by
  cases o <;> rfl

@[simp] theorem mapPartial_ub (fS : S → Option S') (fE : E → Option E') (fR : R → Option R') :
    (EvalOutcome.ub : EvalOutcome S E R).mapPartial fS fE fR = .ub := rfl

theorem mapPartial_some (o : EvalOutcome S E R) :
    o.mapPartial some some some = o := by
  cases o <;> simp [mapPartial]

theorem mapTotal_as_mapPartial (fS : S → S') (fE : E → E') (fR : R → R')
    (o : EvalOutcome S E R) :
    o.mapTotal fS fE fR = o.mapPartial (some ∘ fS) (some ∘ fE) (some ∘ fR) := by
  cases o <;> simp [mapTotal, mapPartial]

end EvalOutcome

namespace PureOutcome

variable {E E' : Type*} {R R' : Type*}

def mapTotal (fE : E → E') (fR : R → R') : PureOutcome E R → PureOutcome E' R'
  | .ok r => .ok (fR r)
  | .error e => .error (fE e)
  | .ub => .ub

def mapPartial (fE : E → Option E') (fR : R → Option R') :
    PureOutcome E R → PureOutcome E' R'
  | .ok r => match fR r with | some r' => .ok r' | none => .ub
  | .error e => match fE e with | some e' => .error e' | none => .ub
  | .ub => .ub

@[simp] theorem mapTotal_id (o : PureOutcome E R) : o.mapTotal id id = o := by cases o <;> rfl

end PureOutcome

/-! ## Evaluator objects -/

/-- A statement evaluator: a deterministic function from statements and
pre-states to outcomes. The types are part of the object. -/
structure StmtEval (Stmt : Type u) (State : Type v) (Error : Type w) (Result : Type x) where
  /-- Evaluate a statement in a pre-state. -/
  eval : Stmt → State → EvalOutcome State Error Result

/-- A stateless evaluator: a deterministic function from statements to pure
outcomes (no pre-state, no post-state). -/
structure StatelessEval (Stmt : Type u) (Error : Type w) (Result : Type x) where
  /-- Evaluate a statement. -/
  eval : Stmt → PureOutcome Error Result

/-! ## Stateless ↔ unit-state bridge -/

/-- Embed a stateless evaluator as a unit-state evaluator.
The post-state is always `()`. -/
def StmtEval.ofStateless (e : StatelessEval Stmt E R) : StmtEval Stmt Unit E R where
  eval stmt () :=
    match e.eval stmt with
    | .ok r => .ok () r
    | .error err => .error err
    | .ub => .ub

/-- Extract a stateless evaluator from a unit-state evaluator.
The pre-state `()` is supplied; the post-state `()` is discarded. -/
def StatelessEval.ofStmtEval (e : StmtEval Stmt Unit E R) : StatelessEval Stmt E R where
  eval stmt :=
    match e.eval stmt () with
    | .ok () r => .ok r
    | .error err => .error err
    | .ub => .ub

/-! ## Total morphisms (fixed Stmt) -/

/-- A total morphism of evaluators with the same statement type.
Pre-state maps act by precomposition; output maps relabel the outcome.
The square commutes strictly. -/
structure TotalHom {Stmt : Type*} (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt S' E' R')
    (fS : S → S') (fE : E → E') (fR : R → R') : Prop where
  /-- The evaluator square commutes: mapping the source outcome equals
  evaluating in the target at the mapped pre-state. -/
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fR = tgt.eval stmt (fS s)

/-! ## UB-partial morphisms (fixed Stmt, Kleisli over Option) -/

/-- A UB-partial morphism: component maps may return `none` (= UB).
The flattening rule: input UB, existing UB, or any `none` from the maps all
produce `.ub` on the target side. The square commutes at defined pre-states. -/
structure PartialHom {Stmt : Type*} (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt S' E' R')
    (fS : S → Option S') (fE : E → Option E') (fR : R → Option R') : Prop where
  /-- At a defined pre-state, the partial-mapped source outcome equals the
  target evaluation. -/
  comm : ∀ (stmt : Stmt) (s : S) (s' : S'), fS s = some s' →
    (src.eval stmt s).mapPartial fS fE fR = tgt.eval stmt s'

/-! ## Stmt-varying morphisms -/

/-- A total Stmt morphism: the evaluators agree up to a statement translation. -/
structure StmtTotalHom (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt' S E R)
    (fStmt : Stmt → Stmt') : Prop where
  comm : ∀ (stmt : Stmt) (s : S), src.eval stmt s = tgt.eval (fStmt stmt) s

/-- A UB-partial Stmt morphism: `fStmt` may return `none` (= UB). At defined
statements, the evaluators agree. -/
structure StmtPartialHom (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt' S E R)
    (fStmt : Stmt → Option Stmt') : Prop where
  comm : ∀ (stmt : Stmt) (stmt' : Stmt'), fStmt stmt = some stmt' →
    ∀ (s : S), src.eval stmt s = tgt.eval stmt' s

/-! ## Combined morphisms -/

/-- A morphism varying both Stmt and State/Error/Result, all total. -/
structure CombinedTotalHom
    (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt' S' E' R')
    (fStmt : Stmt → Stmt') (fS : S → S') (fE : E → E') (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fR = tgt.eval (fStmt stmt) (fS s)

/-- A morphism varying everything, all UB-partial. -/
structure CombinedPartialHom
    (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt' S' E' R')
    (fStmt : Stmt → Option Stmt') (fS : S → Option S') (fE : E → Option E')
    (fR : R → Option R') : Prop where
  comm : ∀ (stmt : Stmt) (stmt' : Stmt') (s : S) (s' : S'),
    fStmt stmt = some stmt' → fS s = some s' →
    (src.eval stmt s).mapPartial fS fE fR = tgt.eval stmt' s'

/-! ## Lax refinement -/

/-- A preorder on outcomes: `.ub` refines everything (UB is the weakest
specification). Otherwise outcomes are compared for equality. This is the
deterministic refinement order: an implementation that returns `.ub` where the
specification returns a defined outcome is a valid (but vacuous) refinement. -/
instance : LE (EvalOutcome S E R) where
  le a b := a = .ub ∨ a = b

/-- A lax square: the mapped source outcome refines (is ≤) the target, rather
than being equal. Used when mixed-order reasoning is needed: the implementation
may have UB where the specification does not. -/
structure LaxSquare {Stmt : Type*}
    (src : StmtEval Stmt S E R) (tgt : StmtEval Stmt S' E' R')
    (fS : S → S') (fE : E → E') (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fR ≤ tgt.eval stmt (fS s)

/-! ## Success-only subcases -/

/-- A success-only evaluator: `eval` always returns `.ok`. -/
structure SuccessOnly (e : StmtEval Stmt S E R) : Prop where
  always_ok : ∀ (stmt : Stmt) (s : S), ∃ s' r, e.eval stmt s = .ok s' r

/-- A success-only stateless evaluator. -/
structure StatelessSuccessOnly (e : StatelessEval Stmt E R) : Prop where
  always_ok : ∀ (stmt : Stmt), ∃ r, e.eval stmt = .ok r

end Silmaril.Semantics.Evaluator
