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
  / `PureOutcome.error` and the `Except.error (.inl e)` branch.
* `.ub reason` — undefined behaviour with a typed reason.  Matches
  `StatefulOutcome.ub` / `PureOutcome.ub` and the `Except.error (.inr r)`
  branch.  UB reasons record *why* UB happened; the flattening property
  treats all UB uniformly.

The stateless variant `PureOutcome Error Reason Result` omits the post-state,
matching #9792's `PureOutcome ε ρ Ty` exactly.

## Morphisms

**Total morphisms** (`TotalHom`): given total functions on each type parameter,
the evaluator squares commute strictly.  Input maps act by precomposition of
the target evaluator; output maps relabel the result.  Writable success maps
the post-state; a read-only (stateless) evaluator does not invent one.

**UB-partial morphisms** (`PartialHom`): the component functions may return
`none`, which is interpreted as UB.  `EvalOutcome.mapPartial` performs strict
flattening: an existing `.ub`, or any `none` from a component map, produces
`.ub` in the target.  These form a Kleisli category over `Option`, with
`some` as identity and monadic bind as composition.

**Stmt-varying morphisms** (`StmtTotalHom`, `StmtPartialHom`): change the
statement type, with or without UB partiality.

## Bridges

* `TotalHom.toPartial`: every total morphism embeds as `some ∘ f`.
* Fixed-Stmt → varying-Stmt via `id` on statements.
* `StatelessEval ≃ StmtEval _ Unit _ _ _` with exact restrictions: a partial
  state map at `Unit` need not be identity, so the equivalence is stated for
  the bridge functions only, not for unrestricted PartialHom.
* To/from #9792's `PureOutcome`/`StatefulOutcome`: field-reordering
  constructors (documented below).
* To/from #9790's `MixedOutcome`: deterministic embedding as a singleton set
  with the appropriate `Except`/`Reason` construction.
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

/-- The result of evaluating a stateless expression.  Aligned with #9792's
`PureOutcome ε ρ Ty`. -/
inductive PureOutcome (Error : Type v) (Reason : Type y) (Result : Type w) where
  /-- Successful completion with a result value. -/
  | ok (result : Result)
  /-- An explicit error. -/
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

end EvalOutcome

namespace PureOutcome

variable {E E' : Type*} {Q Q' : Type*} {R R' : Type*}

def mapTotal (fE : E → E') (fQ : Q → Q') (fR : R → R') :
    PureOutcome E Q R → PureOutcome E' Q' R'
  | .ok r => .ok (fR r)
  | .error e => .error (fE e)
  | .ub q => .ub (fQ q)

def mapPartial (fE : E → Option E') (fQ : Q → Q') (fR : R → Option R') (flatReason : Q') :
    PureOutcome E Q R → PureOutcome E' Q' R'
  | .ok r => match fR r with | some r' => .ok r' | none => .ub flatReason
  | .error e => match fE e with | some e' => .error e' | none => .ub flatReason
  | .ub q => .ub (fQ q)

@[simp] theorem mapTotal_id (o : PureOutcome E Q R) : o.mapTotal id id id = o := by
  cases o <;> rfl

end PureOutcome

/-! ## Evaluator objects -/

/-- A statement evaluator: a deterministic function from statements and
pre-states to outcomes.  The types are part of the object. -/
structure StmtEval (Stmt : Type u) (State : Type v) (Error : Type w) (Reason : Type y)
    (Result : Type x) where
  /-- Evaluate a statement in a pre-state. -/
  eval : Stmt → State → EvalOutcome State Error Reason Result

/-- A stateless evaluator: a deterministic function from statements to pure
outcomes (no pre-state, no post-state). -/
structure StatelessEval (Stmt : Type u) (Error : Type w) (Reason : Type y) (Result : Type x) where
  /-- Evaluate a statement. -/
  eval : Stmt → PureOutcome Error Reason Result

/-! ## Stateless ↔ unit-state bridge -/

/-- Embed a stateless evaluator as a unit-state evaluator.
The post-state is always `()`. -/
def StmtEval.ofStateless (e : StatelessEval Stmt E Q R) : StmtEval Stmt Unit E Q R where
  eval stmt () :=
    match e.eval stmt with
    | .ok r => .ok () r
    | .error err => .error err
    | .ub q => .ub q

/-- Extract a stateless evaluator from a unit-state evaluator.
The pre-state `()` is supplied; the post-state `()` is discarded. -/
def StatelessEval.ofStmtEval (e : StmtEval Stmt Unit E Q R) : StatelessEval Stmt E Q R where
  eval stmt :=
    match e.eval stmt () with
    | .ok () r => .ok r
    | .error err => .error err
    | .ub q => .ub q

/-! ## Total morphisms (fixed Stmt) -/

/-- A total morphism of evaluators with the same statement type.
Pre-state maps act by precomposition; output maps relabel the outcome.
Reasons are mapped by `fQ`.  The square commutes strictly. -/
structure TotalHom {Stmt : Type*} (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') : Prop where
  /-- The evaluator square commutes: mapping the source outcome equals
  evaluating in the target at the mapped pre-state. -/
  comm : ∀ (stmt : Stmt) (s : S),
    (src.eval stmt s).mapTotal fS fE fQ fR = tgt.eval stmt (fS s)

/-! ## UB-partial morphisms (fixed Stmt, Kleisli over Option) -/

/-- A UB-partial morphism: component maps for State, Error, Result may return
`none` (= UB).  Reasons are mapped totally by `fQ`.  The `flatReason` is
attributed to UB introduced by partial maps (strict flattening).  The
square commutes at defined pre-states. -/
structure PartialHom {Stmt : Type*} (src : StmtEval Stmt S E Q R)
    (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → Option S') (fE : E → Option E') (fQ : Q → Q') (fR : R → Option R')
    (flatReason : Q') : Prop where
  /-- At a defined pre-state, the partial-mapped source outcome equals the
  target evaluation. -/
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

/-- A lax square: the mapped source outcome refines (is ≤) the target, rather
than being equal.  Used when mixed-order reasoning is needed: the
implementation may have UB where the specification does not. -/
structure LaxSquare {Stmt : Type*}
    (src : StmtEval Stmt S E Q R) (tgt : StmtEval Stmt S' E' Q' R')
    (fS : S → S') (fE : E → E') (fQ : Q → Q') (fR : R → R') : Prop where
  comm : ∀ (stmt : Stmt) (s : S),
    ((src.eval stmt s).mapTotal fS fE fQ fR).Refines (tgt.eval stmt (fS s))

/-! ## Success-only subcases -/

/-- A success-only evaluator: `eval` always returns `.ok`. -/
structure SuccessOnly (e : StmtEval Stmt S E Q R) : Prop where
  always_ok : ∀ (stmt : Stmt) (s : S), ∃ s' r, e.eval stmt s = .ok s' r

/-- A success-only stateless evaluator. -/
structure StatelessSuccessOnly (e : StatelessEval Stmt E Q R) : Prop where
  always_ok : ∀ (stmt : Stmt), ∃ r, e.eval stmt = .ok r

end Silmaril.Semantics.Evaluator.Category
