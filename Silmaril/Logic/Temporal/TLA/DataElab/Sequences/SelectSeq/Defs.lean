module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs

/-! Checked state expressions whose result is a call to the pinned `SelectSeq`.

`check` lowers the operand and the unary actual with the empty `signature`.
Declarations of the attested Naturals module are tool stubs (`a > b == a = b`),
so `check` rejects any call that reaches one, directly or through an expanded
Sequences body, with `toolStub`. Use `checkMixed` for Naturals arithmetic and
comparisons. `checkMixed` applies the same origin, shape and level checks to a registry
resolved by `Slices.resolve`, and lowers the operand and actual with the
mixed Sequences profile: `Slices.signature` and the profile's resolved-ID
primitive test. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq

open Resolution Data.Tagged

universe u

@[expose] public section

/-- The declaration in the original parsed Sequences module at `Sequences.revision`. -/
def standardId : BindingId := .declared ⟨sequencesId, [.unit 8]⟩

/-- No signature-only expression operators are interpreted by this adapter. -/
abbrev signature : ExternalSignature := fun _ => none

abbrev Expr := Term signature .collections

inductive Diagnostic where
  | resolution (error : Resolution.Diagnostic)
  | levels (error : Levels.Diagnostic)
  | lowering (error : DataElab.Diagnostic)
  | expectedCall (site : Site)
  | wrongOrigin (site : Site) (actual : BindingId)
  | unsupportedActual (site : Site)
  | notClosedState (site : Site)
  /-- The empty-signature `check` reached a declaration of the attested
  Naturals module, whose parsed body is a tool stub. `checkMixed` interprets
  the admitted stubs as Naturals primitives. -/
  | toolStub (site : Site) (stub : BindingId)
  deriving Repr

/-- The operand is closed. The unary actual has one free witness for its
element and uses the same caller valuation as the operand. -/
structure CheckedCall where
  private mk ::
  site : Site
  input : Expr
  elementSlot : Nat
  test : Expr
  inputScope : input.isWellFormed [] = true
  testScope : test.isWellFormed [elementSlot] = true

/-- A checked `SelectSeq` call in the mixed Sequences profile. The operand
and actual are lowered with `Slices.signature`: the pinned Naturals stubs are
primitives at their parsed IDs, the mixed profile's Sequences bodies expand,
and the other Sequences declarations, including `SelectSeq` itself, are
withheld. As in `CheckedCall`, the operand is closed and the actual has one
free witness for its element. -/
structure MixedCall where
  private mk ::
  site : Site
  input : Slices.Expr
  elementSlot : Nat
  test : Slices.Expr
  inputScope : input.isWellFormed [] = true
  testScope : test.isWellFormed [elementSlot] = true

end

section

variable {sig : ExternalSignature}

private def lowerCall (profile : Lowering sig .collections) (allowInstances : Bool)
    (registry : CheckedRegistry) (fuel : Nat) (locals : Context sig .collections)
    (site : Site) (body : Surface.Expr) :
    LowerM (Site × Term sig .collections × Nat × Term sig .collections) := do
  match fuel with
  | 0 => fail site .expansionLimit
  | remaining + 1 =>
    if let .letIn declarations result := body then
      return ← lowerCall profile allowInstances registry remaining
        (← lowerLetContext registry [] locals site declarations) (site.child .body) result
    let .ref (.operator _) [.expr input, actual] [] := body | fail site .invalidExpansion
    let descend := lowerWith registry .collections profile false allowInstances remaining []
    let visit : Visit sig .collections := fun context origin expr =>
      descend context origin (.expression expr)
    let input ← visit locals (site.child (.argument 0)) input
    let argSite := site.child (.argument 1)
    let slot ← freshWitness
    let args := [.expression (.witness slot)]
    let test ← match ← lowerActual registry visit locals argSite (.operator 1) actual with
      | .closure home body captured => applyClosure visit home body captured args
      | .named binding => descend [] argSite (.invoke binding args)
      | _ => fail argSite .invalidExpansion
    if let some prime := input.firstPrime.orElse (fun _ => test.firstPrime) then
      fail prime .primeRequiresLevels
    return (site, input, slot, test)

private def callSite (site : Site) : Surface.Expr → Site × Surface.Expr
  | .letIn _ body => callSite (site.child .body) body
  | body => (site, body)

/-- The checks shared by both profiles: the root definition's result, under
ordinary LET definitions, is an unqualified call resolved to `standardId`;
the actual is a unary LAMBDA or a bare operator name; and the definition is
closed and at most state level. Then the operand and actual are lowered. -/
private def checkCall (registry : CheckedRegistry) (profile : Lowering sig .collections)
    (allowInstances : Bool) (root : ModuleId) (unit maxDepth : Nat) :
    Except Diagnostic (Site × Term sig .collections × Nat × Term sig .collections) := do
  let id : BindingId := .declared ⟨root, [.unit unit]⟩
  let (home, body) ← (definitionBody registry id).mapError .lowering
  let (site, call) := callSite (home.child .body) body
  let .ref (.operator _) [.expr _, actual] [] := call | throw (.expectedCall site)
  let (target, _) ← ((useBinding registry site .application).run 0).mapError .lowering
  unless target.id == standardId && target.kind == .operator &&
      target.slots == [.expression, .operator 1] do
    throw (.wrongOrigin site target.id)
  match actual with
  | .lambda [_] _ | .expr (.ref (.operator (.ident _)) [] []) => pure ()
  | _ => throw (.unsupportedActual (site.child (.argument 1)))
  let levels ← (Levels.check registry).mapError .levels
  let some summary := levels.operatorAt id | throw (.notClosedState site)
  unless summary.result.floor.atMost .state && summary.result.dependencies.isEmpty &&
      summary.requirements.isEmpty do
    throw (.notClosedState site)
  let ((origin, input, slot, test), _) ←
    ((lowerCall profile allowInstances registry maxDepth [] (home.child .body) body).run 0).mapError
      .lowering
  return (origin, input, slot, test)

end

/-- Resolve and level-check a root definition against the original standard
modules. `naturals` and `sequences` are the parsed sources from
`Sequences.revision`, verified by the caller before assigning their reserved
module IDs. The resolver rejects duplicate module IDs in `inputs`.

The result must be an unqualified standard call, optionally under ordinary
LET definitions. Unary lambdas and named operators are applied to a fresh
element witness using their lexical context and ordinary collection lowering.

The signature is empty, so no Naturals operator has an interpretation here.
Every declaration at the reserved Naturals ID is kept as a primitive
(`Slices.naturalsStub`), never expanded from its tool-stub body. A call that
reaches one, in the operand or the actual, directly or through an expanded
Sequences body such as `Len`, `Append` or `Tail`, fails with `toolStub` at the
stub's pinned ID. Operators that a caller module defines, including one
spelled `>` or a decoy module named `Naturals`, expand from their bodies.
Calls whose operand and actual need no Naturals declaration, such as
equality tests over literals and caller variables, are unchanged. Use
`checkMixed` for Naturals arithmetic and comparisons. -/
public def check (naturals sequences : Surface.Module) (inputs : Registry)
    (root : ModuleId) (unit maxDepth : Nat) : Except Diagnostic CheckedCall := do
  let registry ← (resolveWith .namedFunctionInstanceSyntax
    ((naturalsId, .parsed naturals []) ::
      (sequencesId, .parsed sequences [("Naturals", naturalsId)]) :: inputs) root).mapError .resolution
  let profile : Lowering signature .collections := { parsedPrimitive := Slices.naturalsStub }
  let (site, input, slot, test) ← (checkCall registry profile false root unit maxDepth).mapError
    fun
      | .lowering ⟨site, .missingPrimitive stub⟩ =>
        if Slices.naturalsStub stub then .toolStub site stub else .lowering ⟨site, .missingPrimitive stub⟩
      | error => error
  if h : input.isWellFormed [] = true ∧ test.isWellFormed [slot] = true then
    return ⟨site, input, slot, test, h.1, h.2⟩
  else throw (.lowering ⟨site, .invalidExpansion⟩)

/-- Check a root-module definition in a registry from `Slices.resolve`, whose
standards the caller attests as `Slices.Standards` requires. The call,
actual and level checks are those of `check`. The operand and actual are
lowered as `Slices.Checked.lowerState` lowers in the mixed profile, through
checked INSTANCE replay for qualified operands: `Len`, `\o`, `Append`, `Head`,
`Tail` and `SubSeq` expand from their pinned bodies, and the pinned Naturals
stubs stay primitives. `Seq`, a nested `SelectSeq` and the unadmitted
Naturals stubs fail at their pinned IDs. -/
public def checkMixed (checked : Slices.Checked) (unit maxDepth : Nat) :
    Except Diagnostic MixedCall := do
  let profile : Lowering Slices.signature .collections :=
    { parsedPrimitive := Slices.Profile.mixed.keepsPrimitive }
  let (site, input, slot, test) ←
    checkCall checked.registry profile true checked.registry.root unit maxDepth
  if h : input.isWellFormed [] = true ∧ test.isWellFormed [slot] = true then
    return ⟨site, input, slot, test, h.1, h.2⟩
  else throw (.lowering ⟨site, .invalidExpansion⟩)

@[expose] public noncomputable def CheckedCall.evalInput (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) : Value.{u} :=
  call.input.eval (signature := signature) (policy.collectionOperations invalid) policy.booleans
    (fun _ _ impossible => nomatch impossible) valuation
    (fun _ => .set .empty)

@[expose] public noncomputable def CheckedCall.evalTest (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (element : Value.{u}) : Value.{u} :=
  call.test.eval (signature := signature) (policy.collectionOperations invalid) policy.booleans
    (fun _ _ impossible => nomatch impossible) valuation
    (fun slot => if slot = call.elementSlot then element else .set .empty)

/-- Evaluate the source operand once and apply the expanded unary actual to
each element. Values outside the sequence and Boolean domain return `none`. -/
@[expose] public noncomputable def CheckedCall.eval (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) : Option Value.{u} :=
  (call.evalInput policy invalid valuation).selectSeq (call.evalTest policy invalid valuation)

/-- The mixed operand's value. -/
@[expose] public noncomputable def MixedCall.evalInput (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) : Value.{u} :=
  Slices.eval policy collection valuation call.input (fun _ => .set .empty)

/-- The mixed actual applied to one element. -/
@[expose] public noncomputable def MixedCall.evalTest (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (element : Value.{u}) : Value.{u} :=
  Slices.eval policy collection valuation call.test
    (fun slot => if slot = call.elementSlot then element else .set .empty)

/-- As `CheckedCall.eval`, with the mixed profile's Naturals interpretation. -/
@[expose] public noncomputable def MixedCall.eval (call : MixedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) : Option Value.{u} :=
  (call.evalInput policy collection valuation).selectSeq (call.evalTest policy collection valuation)

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq
