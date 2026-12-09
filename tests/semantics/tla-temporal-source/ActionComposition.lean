module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! Parsed action composition `A \cdot B` (Specifying Systems §16.2.3).

The opt-in lowering turns the resolved built-in `\cdot` into `Predicate.compose`.
Its denotation is `Action.compose`: one intermediate valuation of every flexible
declaration ends the left step and starts the right one. The fixture source is
`composition/ActionComposition.tla`; the controls are the other modules there. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.ActionComposition

open DataElab DataElab.Temporal Resolution

private meta abbrev signature : ExternalSignature := fun _ => none
private meta def directory : System.FilePath := "tests/semantics/tla-temporal-source/composition"
private meta def cdot : BindingId := .builtin (.symbol .infix "\\cdot")

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic

private def parseFile (name : String) : IO Surface.Module := do
  let text ← IO.FS.readFile (directory / (name ++ ".tla"))
  IO.ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def single (name : String) : IO CheckedRegistry := do
  let source ← parseFile name
  IO.ofExcept ((resolveWith .levelSyntax [("root", .parsed source [])] "root").mapError reprStr)

private def bindingOf (registry : CheckedRegistry) (name : String) : IO BindingId := do
  let some binding := (registry.moduleAt "root").bind (·.bindingAt (.ident name))
    | throw (IO.userError s!"missing definition {name}")
  return binding.id

private def fixture : IO CheckedRegistry := single "ActionComposition"

private def lowerFixtureAction (name : String) (composition := true) :
    IO (Except Temporal.Diagnostic (CheckedAction signature)) := do
  let registry ← fixture
  return lowerAction registry [] signature 32 (← bindingOf registry name) (composition := composition)

private partial def quoteData (term : DataElab.Term signature) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields =>
    mkAppN (mkConst ctor) (#[mkConst ``signature, mkConst ``Fragment.core] ++ fields)
  match term with
  | .flexible id => return node ``DataElab.Term.flexible #[toExpr id]
  | .boolean value => return node ``DataElab.Term.boolean #[toExpr value]
  | .prime site operand => return node ``DataElab.Term.prime #[toExpr site, ← quoteData operand]
  | .eq neg l r => return node ``DataElab.Term.eq #[toExpr neg, ← quoteData l, ← quoteData r]
  | _ => throwError "unexpected fixture data term: {reprStr term}"

private def quoteChecked (e : ScopedExpr signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePred : Predicate signature → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteChecked e]
  | .binary op p q => do Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePred p, ← quotePred q]
  | .enabled p => do Meta.mkAppM ``Predicate.enabled #[← quotePred p]
  | .compose p q => do Meta.mkAppM ``Predicate.compose #[← quotePred p, ← quotePred q]
  | _ => throwError "unexpected fixture predicate"

private def quoteObs (obs : Observation signature) : Elab.Term.TermElabM Lean.Expr := do
  Meta.mkListLit (mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.core))
    (← obs.mapM quoteChecked)

private partial def quoteForm : Form signature → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePred p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm p, ← quoteForm q]
  | .alwaysBracket p obs => do Meta.mkAppM ``Form.alwaysBracket #[← quotePred p, ← quoteObs obs]
  | _ => throwError "unexpected fixture temporal form"

private def emitAction (name : String) : Elab.Term.TermElabM Lean.Expr := do
  match ← lowerFixtureAction name with
  | .ok action => quotePred action.predicate
  | .error problem => throwError "{name}: {reprStr problem}"

private def emitState (name : String) : Elab.Term.TermElabM Lean.Expr := do
  let registry ← fixture
  match lowerState registry [] signature 32 (← bindingOf registry name) (composition := true) with
  | .ok state => quotePred state.predicate
  | .error problem => throwError "{name}: {reprStr problem}"

private def emitFormula (name : String) : Elab.Term.TermElabM Lean.Expr := do
  let registry ← fixture
  match lowerFormula registry [] signature 32 (← bindingOf registry name) (composition := true) with
  | .ok formula => quoteForm formula.form
  | .error problem => throwError "{name}: {reprStr problem}"

end

/-! ## Controls on admission -/

open Lean in
run_cmd do
  -- Without the opt-in, `\cdot` stays an unsupported built-in data operator.
  let .error (.data ⟨site, .unsupportedBuiltin id⟩) ← lowerFixtureAction "Chain" (composition := false)
    | throwError "Chain lowered without the composition opt-in"
  unless site = ⟨"root", [.unit 3, .body]⟩ && id = cdot do
    throwError "unexpected default rejection at {reprStr site}"
  -- Every source definition at level 2 lowers as an action.
  for name in ["Set", "Copy", "Chain", "Unicode", "Left", "Right", "Mismatch", "Unframed", "Constant"] do
    let .ok _ ← lowerFixtureAction name | throwError "{name} did not lower as an action"
  let registry ← fixture
  let lowerAt := fun name => do
    let id ← bindingOf registry name
    return (lowerState registry [] signature 32 id (composition := true),
      lowerFormula registry [] signature 32 id (composition := true))
  -- A composition is an action: neither a state predicate nor a bare formula.
  let (.error (.wrongLevel _ .state .action), .error (.bareAction _)) ← lowerAt "Chain"
    | throwError "Chain was admitted outside action position"
  let (.error (.wrongLevel _ .state .action), _) ← lowerAt "Constant"
    | throwError "constant operands lowered the composition below action level"

open Lean in
run_cmd do
  -- SANY rejects each of these at level checking; so does the shared checker.
  for (name, origin, condition) in [
      ("CompositionTemporal", [Step.unit 1, .body, .operand 0], Levels.Condition.atMost (.fixed .temporal) .action),
      ("CompositionPrimed", [.unit 1, .body, .operand 0], .atMost (.fixed .action) .state),
      ("CompositionUnchanged", [.unit 1, .body, .operand 0], .atMost (.fixed .action) .state),
      ("CompositionBox", [.unit 1, .body, .operand 0], .nonAction (.fixed .action))] do
    let registry ← single name
    let id ← bindingOf registry "Bad"
    let .error (.levels ⟨_, .failedRequirement requirement⟩) :=
        lowerFormula registry [] signature 32 id (composition := true)
      | throwError "{name}: expected a level rejection"
    unless requirement = ⟨⟨"root", origin⟩, condition⟩ do
      throwError "{name}: unexpected requirement {reprStr requirement}"
  -- Substitution does not distribute over the bound intermediate state, so
  -- INSTANCE replay of `\cdot` is rejected rather than substituted.
  let inner ← parseFile "CompositionInner"
  let host ← parseFile "CompositionHost"
  let registry ← IO.ofExcept ((resolveWith .instanceSyntax
    [("root", .parsed host [("CompositionInner", "inner")]), ("inner", .parsed inner [])]
    "root").mapError reprStr)
  let .error (.levels ⟨_, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩) :=
      lowerAction registry [] signature 32 (← bindingOf registry "Replayed") (composition := true)
    | throwError "instance replay of a composition was not rejected"
  unless origin = ⟨"inner", [.unit 1, .body]⟩ do
    throwError "unexpected replay origin {reprStr origin}"

/-! ## Parsed denotations -/

private noncomputable def set : Predicate signature := by_elab emitAction "Set"
private noncomputable def copy : Predicate signature := by_elab emitAction "Copy"
private noncomputable def chain : Predicate signature := by_elab emitAction "Chain"
private noncomputable def unicode : Predicate signature := by_elab emitAction "Unicode"
private noncomputable def left : Predicate signature := by_elab emitAction "Left"
private noncomputable def right : Predicate signature := by_elab emitAction "Right"
private noncomputable def mismatch : Predicate signature := by_elab emitAction "Mismatch"
private noncomputable def unframed : Predicate signature := by_elab emitAction "Unframed"
private noncomputable def constant : Predicate signature := by_elab emitAction "Constant"
private noncomputable def canChain : Predicate signature := by_elab emitState "CanChain"
private noncomputable def spec : Form signature := by_elab emitFormula "Spec"

/-- Each operand is the lowered body of its own definition, and `⋅` is `\cdot`. -/
theorem chain_eq : chain = set.compose copy := rfl
theorem unicode_eq : unicode = chain := rfl
theorem mismatch_eq : mismatch = left.compose right := rfl
theorem canChain_eq : canChain = chain.enabled := rfl

private def x : BindingId := .declared ⟨"root", [.unit 0, .member 0]⟩
private def y : BindingId := .declared ⟨"root", [.unit 0, .member 1]⟩

private def booleans : Booleans Bool := ⟨true, false, (· = true), rfl, by decide, fun _ _ => false⟩

private noncomputable def interp (ops : DataOperations Bool) : Interpretation Bool signature :=
  ⟨ops, booleans, fun _ _ h => nomatch h⟩

private abbrev S := State Bool

/-- The denotation of a lowered action under the Boolean carrier. -/
private noncomputable def step (ops : DataOperations Bool) (p : Predicate signature) : Action S :=
  p.toAction (interp ops) (fun _ => false)

private theorem bool_and (p q : Prop) :
    booleans.holds (Logic.and.eval booleans (booleans.ofProp p) (booleans.ofProp q)) ↔ p ∧ q := by
  classical
  by_cases p <;> by_cases q <;> simp_all [Logic.eval, Logic.holds, Booleans.ofProp,
    Booleans.IsBoolean, booleans]

private theorem set_iff (ops : DataOperations Bool) (s t : S) : step ops set s t ↔ t x = true := by
  simp [step, set, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, Booleans.holds_ofProp, interp, booleans, x]

private theorem copy_iff (ops : DataOperations Bool) (s t : S) :
    step ops copy s t ↔ t y = s x ∧ t x = s x := by
  simp [step, copy, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp, x, y]

private theorem left_iff (ops : DataOperations Bool) (s t : S) : step ops left s t ↔ t x = true := by
  simp [step, left, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, Booleans.holds_ofProp, interp, booleans, x]

private theorem right_iff (ops : DataOperations Bool) (s t : S) :
    step ops right s t ↔ s x = false ∧ t y = true := by
  simp [step, right, Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
    ScopedExpr.eval, Term.eval, bool_and, interp, x, y]
  exact Iff.rfl

/-- The parsed `\cdot` is the shared intermediate-state equation. -/
theorem compose_shared (ops : DataOperations Bool) (p q : Predicate signature) (s t : S) :
    step ops (p.compose q) s t ↔ ∃ m, step ops p s m ∧ step ops q m t :=
  compose_iff (interp ops) _ p s t q

/-- Positive update chain: `Copy` reads `x` at the intermediate state that `Set`
produced, so the composed step ends with both coordinates `TRUE` from any source. -/
theorem chain_iff (ops : DataOperations Bool) (s t : S) :
    step ops chain s t ↔ t x = true ∧ t y = true := by
  rw [chain_eq, compose_shared]
  simp only [set_iff, copy_iff]
  constructor
  · rintro ⟨m, hm, hy, hx⟩
    exact ⟨hx.trans hm, hy.trans hm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨t, hx, hy.trans hx.symm, rfl⟩

/-- In one step from `x = FALSE`, `Copy` would leave `y = FALSE`; the chain does not. -/
theorem chain_not_single_step (ops : DataOperations Bool) (s t : S) (hs : s x = false)
    (ht : t x = true ∧ t y = true) : step ops chain s t ∧ ¬ step ops copy s t := by
  refine ⟨(chain_iff ops s t).2 ht, fun h => ?_⟩
  have := ((copy_iff ops s t).1 h).1
  rw [ht.2, hs] at this
  exact Bool.noConfusion this

/-- Mismatched middle: `Left` needs `x = TRUE` at the middle state and `Right`
needs `x = FALSE` there, so no shared state exists. -/
theorem mismatch_never (ops : DataOperations Bool) (s t : S) : ¬ step ops mismatch s t := by
  rw [mismatch_eq, compose_shared]
  rintro ⟨m, hl, hr⟩
  have hx := ((right_iff ops m t).1 hr).1
  rw [(left_iff ops s m).1 hl] at hx
  exact Bool.noConfusion hx

/-- Separate witnesses for the two steps exist whenever the target has `y = TRUE`,
so they do not suffice for the composition. -/
theorem mismatch_separate (ops : DataOperations Bool) (s t : S) (ht : t y = true) :
    (∃ m, step ops left s m) ∧ (∃ m, step ops right m t) ∧ ¬ step ops mismatch s t :=
  ⟨⟨fun _ => true, (left_iff ops s _).2 rfl⟩, ⟨fun _ => false, (right_iff ops _ t).2 ⟨rfl, ht⟩⟩,
    mismatch_never ops s t⟩

/-- Full-state existential: `Set` does not frame `y` at the middle state, and the
right operand does not constrain `x'`, so every pair of states is related. -/
theorem unframed_all (ops : DataOperations Bool) (s t : S) : step ops unframed s t := by
  classical
  refine (compose_iff (interp ops) _ _ s t _).2 ⟨fun id => if id = x then true else t id, ?_, ?_⟩ <;>
    simp [Predicate.toAction, Predicate.actionWith, Predicate.actionIn, Predicate.evalIn,
      ScopedExpr.eval, Term.eval, interp, booleans, x]

/-- Constant operands still yield an action-level composition, true on every pair. -/
theorem constant_all (ops : DataOperations Bool) (s t : S) : step ops constant s t :=
  (compose_iff (interp ops) _ _ s t _).2 ⟨s, rfl, rfl⟩

/-- ENABLED of the chain binds both the successor and the middle state. -/
theorem canChain_all (ops : DataOperations Bool) (s : S) :
    canChain.toStatePred (interp ops) (fun _ => false) s := by
  rw [canChain_eq, enabled_iff]
  exact ⟨fun _ => true, (chain_iff ops s _).2 ⟨rfl, rfl⟩⟩

/-- The composition inside a bracketed next-state relation. -/
theorem spec_sat (ops : DataOperations Bool) (σ : Behavior S) :
    (spec.toFormula (interp ops) (fun _ => false)).Sat σ ↔
      σ 0 x = false ∧ ∀ n, (σ (n + 1) x = true ∧ σ (n + 1) y = true) ∨
        (σ (n + 1) x = σ n x ∧ σ (n + 1) y = σ n y) := by
  simp [spec, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Form.binaryFormula, Formula.Sat,
    Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn, Term.eval,
    Action.bracket, Action.unchanged, Action.current, Action.prime, Action.compose,
    bool_and, interp, x, y]
  simp only [Booleans.holds_ofProp]
  refine and_congr Iff.rfl (forall_congr' fun j => or_congr ⟨?_, ?_⟩ Iff.rfl)
  · rintro ⟨m, hm, hy, hx⟩
    exact ⟨hx.trans hm, hy.trans hm⟩
  · rintro ⟨hx, hy⟩
    exact ⟨σ (j + 1), hx, hy.trans hx.symm, rfl⟩

open Lean in
run_cmd do
  let declarations := [``Action.compose_iff, ``Action.compose_separate, ``Action.enabled_compose,
    ``DataElab.Temporal.compose_iff, ``DataElab.Temporal.actionIn_compose,
    ``chain_eq, ``unicode_eq, ``mismatch_eq, ``canChain_eq, ``compose_shared, ``chain_iff,
    ``chain_not_single_step, ``mismatch_never, ``mismatch_separate, ``unframed_all,
    ``constant_all, ``canChain_all, ``spec_sat]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} composition declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.ActionComposition
