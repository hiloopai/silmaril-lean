module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
meta import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! # A LET binder under prime, renamed: compiled reading and kernel claims

The fixture is

```
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

The LET sits under the prime, so `y` expands at the target state, and `x # u`
reads the source state: `Next` means `x' = u' ∧ x ≠ u`. The fresh rename
`y ↦ w` gives `(LET w == x IN w = u)' /\ x # u`.

* **Compiled** (at elaboration time): `Surface.Parser.parseModule`,
  `Resolution.resolveWith .levelSyntax` and `Endpoints.lowerAction` run on the
  source text of every module below. `by_elab` quotes their outputs: the parsed
  tree, the root's binding records and reference table (or the diagnostic), and
  the lowered action.
* **Kernel**: each quoted parse is `rfl`-equal to the `Spec.toSurface`
  embedding of a fragment term, and the renamed fragment term is
  `original.rename "w" letSite`. Each quoted resolution and lowering is
  `rfl`-equal to `Spec.resolve` and `Spec.lower` of the same term. Then
  `Spec.resolve_rename` and `Spec.lower_rename` give `fresh_resolution` (the
  renamed module's compiled table is the original's with the one binding
  respelled) and `fresh_eval` (the two compiled lowered actions agree at every
  endpoint valuation and interpretation). `original_holds` characterizes the
  original over arbitrary endpoints.
* **Controls**: the capturing rename `y ↦ u` and the shadowing rename `y ↦ x`
  fail with `conflictingName` at the LET declaration in both the compiled
  resolver and the model, and neither name is fresh. A binder-only rename
  leaves `y` unknown. The capture reading `(LET y == x IN y = y)'`, the
  current-state reading `(LET y == x IN y' = u)`, and the original are told
  apart at concrete endpoint conditions. The unprimed LET is rejected by the
  action selector as state level.

The kernel does not see the source text, the parser, the resolver or the
lowering: it checks the quoted outputs. The model and the general theorems
cover only the fragment of `AlphaRenaming.Defs`. -/

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming.Examples

open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

/-! ## Fragment terms -/

private def x : Expr := .name "x"
private def u : Expr := .name "u"

private def letPrime (body : Expr) : Spec := ⟨"LetPrime", ["x", "u"], "Next", body⟩

/-- `(LET y == x IN y = u)' /\ x # u` -/
private def original : Spec := letPrime (.conj (.prime (.letIn "y" x (.eq (.name "y") u))) (.neq x u))

/-- The LET declaration, relative to the body of `Next`. -/
private def letSite : Path := [.operand 0, .operand 0, .letDecl 0]

/-- `(LET w == x IN w = u)' /\ x # u` -/
private def fresh : Spec := letPrime (.conj (.prime (.letIn "w" x (.eq (.name "w") u))) (.neq x u))

/-- `(LET u == x IN u = u)' /\ x # u` -/
private def capture : Spec := letPrime (.conj (.prime (.letIn "u" x (.eq u u))) (.neq x u))

/-- `(LET x == x IN x = u)' /\ x # u` -/
private def shadow : Spec := letPrime (.conj (.prime (.letIn "x" x (.eq x u))) (.neq x u))

/-- `(LET w == x IN y = u)' /\ x # u`: the binder renamed without its use. -/
private def binderOnly : Spec := letPrime (.conj (.prime (.letIn "w" x (.eq (.name "y") u))) (.neq x u))

/-- `(LET y == x IN y = y)' /\ x # u`: the meaning the capturing rename would
have if the LET body's `u` were bound by the LET. -/
private def captureReading : Spec :=
  letPrime (.conj (.prime (.letIn "y" x (.eq (.name "y") (.name "y")))) (.neq x u))

/-- `(LET y == x IN y' = u) /\ x # u`: the prime moved onto the use. -/
private def currentReading : Spec :=
  letPrime (.conj (.letIn "y" x (.eq (.prime (.name "y")) u)) (.neq x u))

example : original.rename "w" letSite = some fresh := rfl
example : original.rename "u" letSite = some capture := rfl
example : original.rename "x" letSite = some shadow := rfl

private theorem fresh_w : original.Fresh "w" :=
  ⟨by decide, by decide, rfl, rfl⟩

example : ¬ original.Fresh "u" := fun h => h.not_variable (by decide)
example : ¬ original.Fresh "x" := fun h => h.not_variable (by decide)
example : ¬ original.Fresh "y" := fun h => absurd h.not_declared (by decide)

/-! ## Compiled reading -/

private def noPrimitives : ExternalSignature := fun _ => none

meta section

open Lean Elab Term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for Resolution.BindingKind
deriving instance ToExpr for Resolution.Slot
deriving instance ToExpr for Resolution.Binding
deriving instance ToExpr for Resolution.ReferenceRole
deriving instance ToExpr for Resolution.Reference
deriving instance ToExpr for Resolution.Unsupported
deriving instance ToExpr for Resolution.DiagnosticKind
deriving instance ToExpr for Resolution.Diagnostic
deriving instance ToExpr for AlphaRenaming.Resolved
deriving instance ToExpr for DataElab.Logic

private def surface (name : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ name)) args

private def emptyList (type : Lean.Name) : Lean.Expr :=
  mkApp (mkConst ``List.nil [0]) (mkConst (`Silmaril.Logic.Temporal.TLA.Surface ++ type))

/-- Quote a parsed expression of the fragment. Any other form is an error. -/
private partial def quoteSurface : Surface.Expr → TermElabM Lean.Expr
  | .ref (.operator (.ident spelling)) [] [] =>
    return surface `Expr.ref #[surface `RefHead.operator #[surface `OperatorName.ident #[toExpr spelling]],
      emptyList `OpArg, emptyList `Selector]
  | .postfix .prime operand =>
    return surface `Expr.postfix #[surface `PostfixOp.prime #[], ← quoteSurface operand]
  | .infix (.symbol spelling) left right =>
    return surface `Expr.infix #[surface `InfixOp.symbol #[toExpr spelling], ← quoteSurface left,
      ← quoteSurface right]
  | .letIn [.definition (.operator .ordinary (.ident binder []) definition)] body => do
    let decl := surface `LetDecl.definition #[surface `Definition.operator #[surface `Visibility.ordinary #[],
      surface `OperatorHead.ident #[toExpr binder, emptyList `OperatorDecl], ← quoteSurface definition]]
    return surface `Expr.letIn #[← Meta.mkListLit (mkConst ``Surface.LetDecl) [decl], ← quoteSurface body]
  | expr => throwError "parsed expression outside the fragment: {reprStr expr}"

private def quoteModule : Surface.Module → TermElabM Lean.Expr
  | ⟨name, [], [.variables variables, .definition (.operator .ordinary (.ident definition []) body)]⟩ => do
    let units := [surface `ModuleUnit.variables #[toExpr variables],
      surface `ModuleUnit.definition #[surface `Definition.operator #[surface `Visibility.ordinary #[],
        surface `OperatorHead.ident #[toExpr definition, emptyList `OperatorDecl], ← quoteSurface body]]]
    return surface `Module.mk #[toExpr name, toExpr ([] : List String),
      ← Meta.mkListLit (mkConst ``Surface.ModuleUnit) units]
  | module => throwError "parsed module outside the fragment: {reprStr module}"

private def moduleId : ModuleId := "letprime"

private def source (body : String) : String :=
  s!"---- MODULE LetPrime ----\nVARIABLES x, u\nNext == {body}\n====\n"

private def texts : List (String × String) :=
  [("original", "(LET y == x IN y = u)' /\\ x # u"),
   ("fresh", "(LET w == x IN w = u)' /\\ x # u"),
   ("capture", "(LET u == x IN u = u)' /\\ x # u"),
   ("shadow", "(LET x == x IN x = u)' /\\ x # u"),
   ("binderOnly", "(LET w == x IN y = u)' /\\ x # u"),
   ("captureReading", "(LET y == x IN y = y)' /\\ x # u"),
   ("currentReading", "(LET y == x IN y' = u) /\\ x # u"),
   ("unprimed", "(LET y == x IN y = u) /\\ x # u")]

private def parsed (key : String) : TermElabM Surface.Module := do
  let some body := texts.lookup key | throwError "unknown fixture {key}"
  match Surface.Parser.parseModule (source body) with
  | .ok module => pure module
  | .error diagnostic => throwError "parse {key}: {reprStr diagnostic}"

private def registry (key : String) : TermElabM (Except Diagnostic CheckedRegistry) := do
  return resolveWith .levelSyntax [(moduleId, .parsed (← parsed key) [])] moduleId

private def emitParsed (key : String) : TermElabM Lean.Expr := do quoteModule (← parsed key)

private def emitResolved (key : String) : TermElabM Lean.Expr := do
  let result : Except Diagnostic Resolved := match ← registry key with
    | .error diagnostic => .error diagnostic
    | .ok checked => match checked.moduleAt moduleId with
      | some root => .ok ⟨root.bindings, root.references⟩
      | none => .error ⟨⟨moduleId, []⟩, .unknownModule moduleId⟩
  let diagnostic := Lean.mkConst ``Resolution.Diagnostic
  let resolved := Lean.mkConst ``AlphaRenaming.Resolved
  return match result with
    | .ok value => mkApp3 (Lean.mkConst ``Except.ok [0, 0]) diagnostic resolved (toExpr value)
    | .error value => mkApp3 (Lean.mkConst ``Except.error [0, 0]) diagnostic resolved (toExpr value)

private def node (ctor : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst ctor) (#[Lean.mkConst ``noPrimitives, Lean.mkConst ``Fragment.core] ++ args)

private def signature : ExternalSignature := fun _ => none

private partial def quoteTerm : Term signature → TermElabM Lean.Expr
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | term => throwError "unexpected lowered fixture term {reprStr term}"

private def action (key : String) :
    TermElabM (Except Endpoints.Diagnostic (Endpoints.CheckedAction signature)) := do
  match ← registry key with
  | .error diagnostic => throwError "resolve {key}: {reprStr diagnostic}"
  | .ok checked => return Endpoints.lowerAction checked [] signature 24 (.declared ⟨moduleId, [.unit 1]⟩)

private def emitAction (key : String) : TermElabM Lean.Expr := do
  match ← action key with
  | .error diagnostic => throwError "lower {key}: {reprStr diagnostic}"
  | .ok lowered =>
    return mkApp3 (Lean.mkConst ``Endpoints.CheckedAction.mk) (Lean.mkConst ``noPrimitives)
      (← quoteTerm lowered.term) (← Meta.mkEqRefl (toExpr true))

end

-- The unprimed LET reads one state: the action selector rejects it as state level.
#guard match (do
    let module ← (Surface.Parser.parseModule (source "(LET y == x IN y = u) /\\ x # u")).mapError reprStr
    let checked ← (resolveWith .levelSyntax [(moduleId, .parsed module [])] moduleId).mapError reprStr
    pure (Endpoints.lowerAction checked [] signature 24 (.declared ⟨moduleId, [.unit 1]⟩)) :
    Except String _) with
  | .ok (.error (.wrongLevel site .action .state)) => site = ⟨moduleId, [.unit 1, .body]⟩
  | _ => false

private noncomputable def parsedOriginal : Surface.Module := by_elab emitParsed "original"
private noncomputable def parsedFresh : Surface.Module := by_elab emitParsed "fresh"
private noncomputable def parsedCapture : Surface.Module := by_elab emitParsed "capture"
private noncomputable def parsedShadow : Surface.Module := by_elab emitParsed "shadow"
private noncomputable def parsedBinderOnly : Surface.Module := by_elab emitParsed "binderOnly"
private noncomputable def parsedCaptureReading : Surface.Module := by_elab emitParsed "captureReading"
private noncomputable def parsedCurrentReading : Surface.Module := by_elab emitParsed "currentReading"

private noncomputable def resolvedOriginal : Except Diagnostic Resolved := by_elab emitResolved "original"
private noncomputable def resolvedFresh : Except Diagnostic Resolved := by_elab emitResolved "fresh"
private noncomputable def resolvedCapture : Except Diagnostic Resolved := by_elab emitResolved "capture"
private noncomputable def resolvedShadow : Except Diagnostic Resolved := by_elab emitResolved "shadow"
private noncomputable def resolvedBinderOnly : Except Diagnostic Resolved :=
  by_elab emitResolved "binderOnly"

private noncomputable def actionOriginal : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "original"
private noncomputable def actionFresh : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "fresh"
private noncomputable def actionCaptureReading : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "captureReading"
private noncomputable def actionCurrentReading : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "currentReading"

/-! ## The parsed trees are the fragment terms -/

theorem parsed_original : parsedOriginal = original.toSurface := rfl
theorem parsed_fresh : parsedFresh = fresh.toSurface := rfl
theorem parsed_capture : parsedCapture = capture.toSurface := rfl
theorem parsed_shadow : parsedShadow = shadow.toSurface := rfl
theorem parsed_binderOnly : parsedBinderOnly = binderOnly.toSurface := rfl
theorem parsed_captureReading : parsedCaptureReading = captureReading.toSurface := rfl
theorem parsed_currentReading : parsedCurrentReading = currentReading.toSurface := rfl

/-! ## The compiled resolution is the model's -/

private def letId : BindingId := .declared ⟨"letprime", [.unit 1, .body] ++ letSite⟩
private def xId : BindingId := .declared ⟨"letprime", [.unit 0, .member 0]⟩
private def uId : BindingId := .declared ⟨"letprime", [.unit 0, .member 1]⟩

private def originalResolved : Resolved :=
  match original.resolve "letprime" with
  | .ok resolved => resolved
  | .error _ => ⟨[], []⟩

private theorem original_ok : original.resolve "letprime" = .ok originalResolved := rfl

theorem resolved_original : resolvedOriginal = original.resolve "letprime" := rfl
theorem resolved_fresh : resolvedFresh = fresh.resolve "letprime" := rfl
theorem resolved_capture : resolvedCapture = capture.resolve "letprime" := rfl
theorem resolved_shadow : resolvedShadow = shadow.resolve "letprime" := rfl
theorem resolved_binderOnly : resolvedBinderOnly = binderOnly.resolve "letprime" := rfl

/-- The LET use reads the LET declaration, and the definition reads `x`. -/
example : ([.unit 1, .body, .operand 0, .operand 0, .body, .operand 0], ⟨letId, .application⟩) ∈
    originalResolved.references := by decide
example : ([.unit 1, .body, .operand 0, .operand 0, .letDecl 0, .body], ⟨xId, .application⟩) ∈
    originalResolved.references := by decide

/-- **Resolution is preserved.** The renamed module's compiled binding records
and reference table are the original's with the LET binding respelled `w`. This
is derived from `Spec.resolve_rename`, not by evaluating the renamed module. -/
theorem fresh_resolution : resolvedFresh = .ok (originalResolved.respell letId "w") := by
  rw [resolved_fresh]
  exact Spec.resolve_rename fresh_w original_ok rfl

theorem fresh_references :
    (resolvedFresh.map (·.references)) = (resolvedOriginal.map (·.references)) := by
  rw [fresh_resolution, resolved_original, original_ok]
  rfl

/-! ## The compiled lowering is the model's -/

private def originalTerm : Term noPrimitives :=
  (original.lower "letprime").getD (.boolean false)

private theorem original_lower : original.lower "letprime" = some originalTerm := rfl

theorem action_original : actionOriginal.term = originalTerm := rfl
theorem action_fresh : some actionFresh.term = fresh.lower "letprime" := rfl

/-- **Lowered satisfaction is preserved.** The two compiled actions take the
same value at every endpoint valuation, in every interpretation. -/
theorem fresh_eval {V : Type} (ops : DataOperations V) (B : Booleans V)
    (external : ExternalInterpretation V noPrimitives) (endpoints : Endpoints.EndpointValuation V) :
    actionFresh.eval ops B external endpoints = actionOriginal.eval ops B external endpoints := by
  have lowered : fresh.lower "letprime" = some originalTerm :=
    Spec.lower_rename (site := letSite) fresh_w original_ok original_lower rfl
  rw [← action_fresh, ← action_original] at lowered
  unfold Endpoints.CheckedAction.eval
  rw [Option.some.inj lowered]

/-! ## Meaning over arbitrary endpoints -/

private theorem holds_and {V : Type} (B : Booleans V) (p q : Prop) :
    B.holds (Logic.and.eval B (B.ofProp p) (B.ofProp q)) ↔ p ∧ q := by
  classical
  have distinct : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, B.holds_true,
      B.not_holds_false, distinct]

private theorem action_captureReading :
    some actionCaptureReading.term = captureReading.lower "letprime" := rfl
private theorem action_currentReading :
    some actionCurrentReading.term = currentReading.lower "letprime" := rfl

variable {V : Type} (ops : DataOperations V) (B : Booleans V)
  (external : ExternalInterpretation V noPrimitives) (e : Endpoints.EndpointValuation V)

/-- `Next` holds exactly when the target states agree on `x` and `u` and the
source states do not. -/
theorem original_holds :
    B.holds (actionOriginal.eval ops B external e) ↔ e.target xId = e.target uId ∧ e.source xId ≠ e.source uId := by
  rw [Endpoints.CheckedAction.eval, action_original]
  exact holds_and B _ _

theorem captureReading_holds :
    B.holds (actionCaptureReading.eval ops B external e) ↔
      e.target xId = e.target xId ∧ e.source xId ≠ e.source uId := by
  rw [Endpoints.CheckedAction.eval]
  exact holds_and B _ _

theorem currentReading_holds :
    B.holds (actionCurrentReading.eval ops B external e) ↔
      e.target xId = e.source uId ∧ e.source xId ≠ e.source uId := by
  rw [Endpoints.CheckedAction.eval]
  exact holds_and B _ _

/-- Control: with distinct target values the original fails, while the reading
in which the LET captures `u` holds. -/
example (target : e.target xId ≠ e.target uId) (source : e.source xId ≠ e.source uId) :
    ¬ B.holds (actionOriginal.eval ops B external e) ∧
      B.holds (actionCaptureReading.eval ops B external e) :=
  ⟨fun h => target ((original_holds ops B external e).mp h).1,
   (captureReading_holds ops B external e).mpr ⟨rfl, source⟩⟩

/-- Control: when `x` and `u` move to a common new value, the original holds and
the reading that evaluates `u` at the source state fails. -/
example (agree : e.target xId = e.target uId) (moved : e.target xId ≠ e.source uId)
    (source : e.source xId ≠ e.source uId) :
    B.holds (actionOriginal.eval ops B external e) ∧
      ¬ B.holds (actionCurrentReading.eval ops B external e) :=
  ⟨(original_holds ops B external e).mpr ⟨agree, source⟩,
   fun h => moved ((currentReading_holds ops B external e).mp h).1⟩

/-! ## Capturing, shadowing and binder-only renames are rejected -/

theorem capture_rejected :
    resolvedCapture = .error ⟨⟨"letprime", [.unit 1, .body] ++ letSite⟩,
      .conflictingName (.ident "u") uId⟩ := rfl

theorem shadow_rejected :
    resolvedShadow = .error ⟨⟨"letprime", [.unit 1, .body] ++ letSite⟩,
      .conflictingName (.ident "x") xId⟩ := rfl

theorem binderOnly_rejected :
    resolvedBinderOnly = .error ⟨⟨"letprime", [.unit 1, .body, .operand 0, .operand 0, .body,
      .operand 0]⟩, .unknownName (.ident "y")⟩ := rfl

open Lean in
run_cmd do
  let declarations := [``Expr.resolve_rename, ``Expr.resolve_capture, ``Spec.resolve_rename,
    ``Spec.lower_rename, ``Spec.eval_rename, ``parsed_original, ``parsed_fresh, ``resolved_original,
    ``resolved_fresh, ``fresh_resolution, ``fresh_references, ``action_original, ``action_fresh,
    ``fresh_eval, ``original_holds, ``captureReading_holds, ``currentReading_holds,
    ``capture_rejected, ``shadow_rejected, ``binderOnly_rejected]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- `fresh_resolution` and `fresh_eval` go through the general theorems.
  let env ← getEnv
  for (root, required) in [(``fresh_resolution, ``Spec.resolve_rename),
      (``fresh_eval, ``Spec.lower_rename)] do
    let some info := env.find? root | throwError "missing {root}"
    unless info.getUsedConstantsAsSet.contains required do
      throwError "{root} does not use {required}"

end Silmaril.Logic.Temporal.TLA.AlphaRenaming.Examples
