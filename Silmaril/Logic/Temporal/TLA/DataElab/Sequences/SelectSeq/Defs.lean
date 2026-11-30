module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs

/-! Checked state expressions whose result is a call to the pinned `SelectSeq`. -/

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

end

private def lowerCall (registry : CheckedRegistry) (fuel : Nat) (locals : Context signature .collections)
    (site : Site) (body : Surface.Expr) : LowerM (Site × Expr × Nat × Expr) := do
  match fuel with
  | 0 => fail site .expansionLimit
  | remaining + 1 =>
    if let .letIn declarations result := body then
      return ← lowerCall registry remaining (← lowerLetContext locals site declarations)
        (site.child .body) result
    let .ref (.operator _) [.expr input, actual] [] := body | fail site .invalidExpansion
    let visit : Visit signature .collections := fun context origin expr =>
      lower registry .collections false false remaining [] context origin (.expression expr)
    let input ← visit locals (site.child (.argument 0)) input
    let argSite := site.child (.argument 1)
    let slot ← freshWitness
    let args := [.expression (.witness slot)]
    let test ← match ← lowerActual registry visit locals argSite (.operator 1) actual with
      | .closure home body captured => applyClosure visit home body captured args
      | .named binding =>
        lower registry .collections false false remaining [] [] argSite (.invoke binding args)
      | _ => fail argSite .invalidExpansion
    if let some prime := input.firstPrime.orElse (fun _ => test.firstPrime) then
      fail prime .primeRequiresLevels
    return (site, input, slot, test)

private def callSite (site : Site) : Surface.Expr → Site × Surface.Expr
  | .letIn _ body => callSite (site.child .body) body
  | body => (site, body)

/-- Resolve and level-check a root definition against the original standard
modules. `naturals` and `sequences` are the parsed sources from
`Sequences.revision`, verified by the caller before assigning their reserved
module IDs. The resolver rejects duplicate module IDs in `inputs`.

The result must be an unqualified standard call, optionally under ordinary
LET definitions. Unary lambdas and named operators are applied to a fresh
element witness using their lexical context and ordinary collection lowering. -/
public def check (naturals sequences : Surface.Module) (inputs : Registry)
    (root : ModuleId) (unit maxDepth : Nat) : Except Diagnostic CheckedCall := do
  let registry ← (resolveWith .namedFunctionInstanceSyntax
    ((naturalsId, .parsed naturals []) ::
      (sequencesId, .parsed sequences [("Naturals", naturalsId)]) :: inputs) root).mapError .resolution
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
    ((lowerCall registry maxDepth [] (home.child .body) body).run 0).mapError .lowering
  if h : input.isWellFormed [] = true ∧ test.isWellFormed [slot] = true then
    return ⟨origin, input, slot, test, h.1, h.2⟩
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

end Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq
