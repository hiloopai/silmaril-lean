module

public import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
meta import Silmaril.Logic.Temporal.TLA.PassReference.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean

/-! # Certified compiled lowering on parsed sources, with controls

Two parsed clients:

```
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

is the intact fixture of `AlphaRenaming.Examples`, and

```
---- MODULE PassReference ----
CONSTANT c
VARIABLES x, u
Next == LET y == x IN (y' = u /\ ~(x = c)) \/ (u' # u => FALSE)
====
```

adds a constant, `~`, `\/`, `=>` and `FALSE`, and a LET around primes.

* **Compiled** (at elaboration time): `Surface.Parser.parseModule`,
  `Resolution.resolveWith .levelSyntax` and `PassReference.lowerActionCertified`
  run on the source text. The compiled lowering of `Next` is checked against
  the input the compiled certificate selected from the registry. `by_elab`
  quotes that certificate's input (home site, parsed body, reference table,
  binding records) and the compiled action.
* **Kernel**: the quoted input certifies the quoted action term (`decide`),
  and `Input.certifies_denote` gives the action's value at every endpoint
  valuation. The meaning of each client is derived from the general theorem
  and the reference denotation, not from the compiled term.
* **Controls** (kernel): the certificate check rejects the compiled action
  against an input whose reference table retargets one use (binding identity),
  a term with a prime removed or its site moved (priming), an input with
  another body or home site (input), and a term with a flipped `#` or swapped
  variable (output). The moved-prime source is certified separately and the two
  certificates do not cross. **Compiled controls**: a body with `\in` and a
  body calling another definition lower as before and get no certificate, and
  a state-level body keeps its `wrongLevel` diagnostic.

The kernel does not see the source text, the parser, the resolver, the level
check or the compiled lowering. It checks the quoted outputs, and the general
theorems hold for any input. -/

namespace Silmaril.Logic.Temporal.TLA.PassReference.Examples

open Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported

private def noPrimitives : ExternalSignature := fun _ => none

/-! ## Compiled reading -/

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
  | .prefix .negation operand =>
    return surface `Expr.prefix #[surface `PrefixOp.negation #[], ← quoteSurface operand]
  | .infix (.symbol spelling) left right =>
    return surface `Expr.infix #[surface `InfixOp.symbol #[toExpr spelling], ← quoteSurface left,
      ← quoteSurface right]
  | .letIn [.definition (.operator .ordinary (.ident binder []) definition)] body => do
    let decl := surface `LetDecl.definition #[surface `Definition.operator #[surface `Visibility.ordinary #[],
      surface `OperatorHead.ident #[toExpr binder, emptyList `OperatorDecl], ← quoteSurface definition]]
    return surface `Expr.letIn #[← Meta.mkListLit (mkConst ``Surface.LetDecl) [decl], ← quoteSurface body]
  | expr => throwError "parsed expression outside the fragment: {reprStr expr}"

private def quoteInput (input : Input) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``Input.mk) #[toExpr input.home, ← quoteSurface input.body,
    toExpr input.references, toExpr input.bindings]

private def node (ctor : Lean.Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (Lean.mkConst ctor) (#[Lean.mkConst ``noPrimitives, Lean.mkConst ``Fragment.core] ++ args)

private def signature : ExternalSignature := fun _ => none

private partial def quoteTerm : Term signature → TermElabM Lean.Expr
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .not operand => return node ``Term.not #[← quoteTerm operand]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .logic op left right => return node ``Term.logic #[toExpr op, ← quoteTerm left, ← quoteTerm right]
  | term => throwError "unexpected lowered fixture term {reprStr term}"

private def letPrimeSource (body : String) : String :=
  s!"---- MODULE LetPrime ----\nVARIABLES x, u\nNext == {body}\n====\n"

private def clientSource : String :=
  "---- MODULE PassReference ----\nCONSTANT c\nVARIABLES x, u\n" ++
    "Next == LET y == x IN (y' = u /\\ ~(x = c)) \\/ (u' # u => FALSE)\n====\n"

/-- `(module id, source, unit of Next)` for each fixture. -/
private def fixtures : List (String × String × String × Nat) :=
  [("letPrime", "letprime", letPrimeSource "(LET y == x IN y = u)' /\\ x # u", 1),
   ("currentReading", "letprime", letPrimeSource "(LET y == x IN y' = u) /\\ x # u", 1),
   ("client", "passref", clientSource, 2)]

private def certified (key : String) :
    TermElabM ((registry : CheckedRegistry) × (id : BindingId) ×
      CertifiedAction registry signature id) := do
  let some (moduleId, text, unit) := fixtures.lookup key | throwError "unknown fixture {key}"
  let module ← match Surface.Parser.parseModule text with
    | .ok module => pure module
    | .error diagnostic => throwError "parse {key}: {reprStr diagnostic}"
  let registry ← match resolveWith .levelSyntax [(moduleId, .parsed module [])] moduleId with
    | .ok registry => pure registry
    | .error diagnostic => throwError "resolve {key}: {reprStr diagnostic}"
  let id : BindingId := .declared ⟨moduleId, [.unit unit]⟩
  match lowerActionCertified registry [] signature 24 id with
  | .error diagnostic => throwError "lower {key}: {reprStr diagnostic}"
  | .ok (_, none) => throwError "no certificate for {key}"
  | .ok (_, some certificate) => return ⟨registry, id, certificate⟩

private def emitInput (key : String) : TermElabM Lean.Expr := do
  let ⟨_, _, certificate⟩ ← certified key
  quoteInput certificate.input

private def emitAction (key : String) : TermElabM Lean.Expr := do
  let ⟨_, _, certificate⟩ ← certified key
  return mkApp3 (Lean.mkConst ``Endpoints.CheckedAction.mk) (Lean.mkConst ``noPrimitives)
    (← quoteTerm certificate.action.term) (← Meta.mkEqRefl (toExpr true))

/-- Lower the definition at `[.unit unit]` with and without the certificate. -/
private def compiled (moduleId text : String) (unit : Nat) :
    Except String (Except Endpoints.Diagnostic (Endpoints.CheckedAction signature) ×
      Except Endpoints.Diagnostic (Endpoints.CheckedAction signature × Bool)) := do
  let module ← (Surface.Parser.parseModule text).mapError reprStr
  let registry ← (resolveWith .levelSyntax [(moduleId, .parsed module [])] moduleId).mapError reprStr
  let id : BindingId := .declared ⟨moduleId, [.unit unit]⟩
  return (Endpoints.lowerAction registry [] signature 24 id,
    (lowerActionCertified registry [] signature 24 id).map fun (action, certificate) =>
      (action, certificate.isSome))

/-- The compiled result is unchanged and carries no certificate. -/
private def uncertified (moduleId text : String) (unit : Nat) : Bool :=
  match compiled moduleId text unit with
  | .ok (.ok plain, .ok (action, false)) => reprStr plain.term == reprStr action.term
  | _ => false

end

/-! ## Compiled controls: defaults are preserved outside the fragment -/


-- `\in` lowers to a membership term, outside the certificate's fragment.
#guard uncertified "letprime" (letPrimeSource "x \\in {u} /\\ x' = u") 1

-- A call of another definition is expanded by the compiled lowering; the
-- certificate admits only LET binders, variables, constants and literals.
#guard uncertified "letprime"
  "---- MODULE LetPrime ----\nVARIABLES x, u\nInc == x' = u\nNext == Inc /\\ x # u\n====\n" 2

-- The certified clients do get a certificate from the compiled path.
#guard match compiled "letprime" (letPrimeSource "(LET y == x IN y = u)' /\\ x # u") 1 with
  | .ok (.ok _, .ok (_, true)) => true
  | _ => false

-- The state-level body keeps the compiled diagnostic.
#guard match compiled "letprime" (letPrimeSource "(LET y == x IN y = u) /\\ x # u") 1 with
  | .ok (.error (.wrongLevel site .action .state), .error (.wrongLevel site' .action .state)) =>
    site = ⟨"letprime", [.unit 1, .body]⟩ && site' = site
  | _ => false

/-! ## Quoted compiled outputs -/

private noncomputable def letPrimeInput : Input := by_elab emitInput "letPrime"
private noncomputable def letPrimeAction : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "letPrime"
private noncomputable def currentInput : Input := by_elab emitInput "currentReading"
private noncomputable def currentAction : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "currentReading"
private noncomputable def clientInput : Input := by_elab emitInput "client"
private noncomputable def clientAction : Endpoints.CheckedAction noPrimitives :=
  by_elab emitAction "client"

theorem letPrime_certified : letPrimeInput.certifies letPrimeAction.term = true := by decide
theorem current_certified : currentInput.certifies currentAction.term = true := by decide
theorem client_certified : clientInput.certifies clientAction.term = true := by decide

/-! ## Meaning, derived from the general theorem -/

private def xLet : BindingId := .declared ⟨"letprime", [.unit 0, .member 0]⟩
private def uLet : BindingId := .declared ⟨"letprime", [.unit 0, .member 1]⟩
private def cId : BindingId := .declared ⟨"passref", [.unit 0, .member 0]⟩
private def xId : BindingId := .declared ⟨"passref", [.unit 1, .member 0]⟩
private def uId : BindingId := .declared ⟨"passref", [.unit 1, .member 1]⟩

section Meaning

variable {V : Type} (ops : DataOperations V) (B : Booleans V)
  (external : ExternalInterpretation V noPrimitives) (e : Endpoints.EndpointValuation V)

private theorem distinct : B.trueValue ≠ B.falseValue :=
  fun h => B.not_holds_false (h ▸ B.holds_true)

private theorem eval_ofProp (op : Logic) (p q : Prop) :
    op.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (op.holds p q) := by
  classical
  have := distinct B
  cases op <;> by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, B.holds_true,
      B.not_holds_false, this, this.symm]

private theorem negate_ofProp (p : Prop) : Booleans.negate B (B.ofProp p) = B.ofProp ¬p := by
  simp [Booleans.negate, Booleans.isBoolean_ofProp, Booleans.holds_ofProp]

/-- The action's value is its input's reference meaning, from the certificate. -/
private theorem eval_of_certified {input : Input} {action : Endpoints.CheckedAction noPrimitives}
    (certified : input.certifies action.term = true) {meaning : Meaning V}
    (denoted : input.denoteBody ops B e.rigid = some meaning) :
    action.eval ops B external e = meaning e.source e.target := by
  obtain ⟨meaning', denoted', evaluates⟩ := Input.certifies_denote ops B external e.rigid certified
  rw [denoted] at denoted'
  cases denoted'
  exact evaluates _ _ _

/-- `Next` of `LetPrime` holds exactly when the target states agree on `x` and
`u` and the source states do not. -/
theorem letPrime_holds :
    B.holds (letPrimeAction.eval ops B external e) ↔
      e.target xLet = e.target uLet ∧ e.source xLet ≠ e.source uLet := by
  rw [eval_of_certified ops B external e letPrime_certified (meaning := fun current next =>
    Logic.and.eval B (B.ofProp (next xLet = next uLet)) (B.ofProp ¬current xLet = current uLet)) rfl,
    eval_ofProp, Booleans.holds_ofProp]
  rfl

/-- With the prime moved onto the use, `u` is read at the source state. -/
theorem current_holds :
    B.holds (currentAction.eval ops B external e) ↔
      e.target xLet = e.source uLet ∧ e.source xLet ≠ e.source uLet := by
  rw [eval_of_certified ops B external e current_certified (meaning := fun current next =>
    Logic.and.eval B (B.ofProp (next xLet = current uLet)) (B.ofProp ¬current xLet = current uLet)) rfl,
    eval_ofProp, Booleans.holds_ofProp]
  rfl

/-- `Next` of `PassReference` holds exactly when `x' = u` and `x ≠ c`, or `u`
is unchanged. -/
theorem client_holds :
    B.holds (clientAction.eval ops B external e) ↔
      (e.target xId = e.source uId ∧ e.source xId ≠ e.rigid cId) ∨ e.target uId = e.source uId := by
  have hfalse : B.falseValue = B.ofProp False := (Booleans.ofProp_false B).symm
  rw [eval_of_certified ops B external e client_certified (meaning := fun current next =>
    Logic.or.eval B
      (Logic.and.eval B (B.ofProp (next xId = current uId))
        (Booleans.negate B (B.ofProp (current xId = e.rigid cId))))
      (Logic.implies.eval B (B.ofProp ¬next uId = current uId) B.falseValue)) rfl,
    negate_ofProp, hfalse, eval_ofProp, eval_ofProp, eval_ofProp, Booleans.holds_ofProp]
  simp only [Logic.holds]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr (Classical.byContradiction h)
  · rintro (h | h)
    · exact .inl h
    · exact .inr fun moved => moved h

/-- Control: when `x` and `u` move to a common new value, `LetPrime` holds and
the moved-prime reading fails. -/
example (agree : e.target xLet = e.target uLet) (moved : e.target xLet ≠ e.source uLet)
    (source : e.source xLet ≠ e.source uLet) :
    B.holds (letPrimeAction.eval ops B external e) ∧
      ¬ B.holds (currentAction.eval ops B external e) :=
  ⟨(letPrime_holds ops B external e).mpr ⟨agree, source⟩,
   fun h => moved ((current_holds ops B external e).mp h).1⟩

end Meaning

/-! ## Controls: the certificate binds identity, priming, input and output -/

/-- Retarget the reference at `path` to `id`. -/
private def retarget (path : Path) (id : BindingId) (input : Input) : Input :=
  { input with references := input.references.map fun (at_, reference) =>
      if at_ = path then (at_, { reference with target := id }) else (at_, reference) }

private def nextBody (unit : Nat) (rest : Path) : Path :=
  [.unit unit, .body] ++ rest
private def letUse : Path := nextBody 1 [.operand 0, .operand 0, .body, .operand 0]
private def xUse : Path := nextBody 1 [.operand 1, .operand 0]

/-- Binding identity: the LET use read as `u`, or the source `x` read as `u`. -/
example : (retarget letUse uLet letPrimeInput).certifies letPrimeAction.term = false := by decide
example : (retarget xUse uLet letPrimeInput).certifies letPrimeAction.term = false := by decide
/-- Binding identity: the client's `c` read as the variable `u`. -/
example : (retarget (nextBody 2 [.body, .operand 0, .operand 1, .operand 0, .operand 1]) uId
    clientInput).certifies clientAction.term = false := by decide

/-- Drop the outermost prime of the left conjunct, or move its site. -/
private def unprime : Term noPrimitives → Term noPrimitives
  | .logic op (.prime _ operand) right => .logic op operand right
  | term => term
private def resite : Term noPrimitives → Term noPrimitives
  | .logic op (.prime site operand) right => .logic op (.prime (site.child .body) operand) right
  | term => term

/-- Priming: a removed or relocated prime is rejected. -/
example : letPrimeInput.certifies (unprime letPrimeAction.term) = false := by decide
example : letPrimeInput.certifies (resite letPrimeAction.term) = false := by decide
/-- Priming: the original and moved-prime certificates do not cross. -/
example : letPrimeInput.certifies currentAction.term = false := by decide
example : currentInput.certifies letPrimeAction.term = false := by decide

/-- Input: the same reference table with the moved-prime body, or another home. -/
example : { letPrimeInput with body := currentInput.body }.certifies letPrimeAction.term = false := by
  decide
example : { letPrimeInput with home := ⟨"letprime", [.unit 0]⟩ }.certifies letPrimeAction.term = false := by
  decide

/-- Flip `#` to `=`, or swap the variable read in the right conjunct. -/
private def flip : Term noPrimitives → Term noPrimitives
  | .logic op left (.eq negated l r) => .logic op left (.eq (!negated) l r)
  | term => term
private def swap : Term noPrimitives → Term noPrimitives
  | .logic op left (.eq negated _ r) => .logic op left (.eq negated r r)
  | term => term

/-- Output: a flipped `#` or a swapped variable is rejected. -/
example : letPrimeInput.certifies (flip letPrimeAction.term) = false := by decide
example : letPrimeInput.certifies (swap letPrimeAction.term) = false := by decide

/-! ## Audit -/

open Lean in
run_cmd do
  let declarations := [``Input.lower_denote, ``Input.certifies_denote, ``CertifiedAction.eval_denote,
    ``lowerActionCertified_fst, ``Term.sameCore_eq, ``letPrime_certified, ``current_certified,
    ``client_certified, ``letPrime_holds, ``current_holds, ``client_holds]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- Each client's meaning goes through the general theorem.
  let env ← getEnv
  let some info := env.find? ``eval_of_certified | throwError "missing eval_of_certified"
  unless info.getUsedConstantsAsSet.contains ``Input.certifies_denote do
    throwError "eval_of_certified does not use Input.certifies_denote"
  for root in [``letPrime_holds, ``current_holds, ``client_holds] do
    let some info := env.find? root | throwError "missing {root}"
    unless info.getUsedConstantsAsSet.contains ``eval_of_certified do
      throwError "{root} does not use eval_of_certified"

end Silmaril.Logic.Temporal.TLA.PassReference.Examples
