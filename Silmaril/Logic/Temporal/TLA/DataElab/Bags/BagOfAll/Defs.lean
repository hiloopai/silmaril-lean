module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs

/-! Checked state expressions whose result is a call to the pinned `BagOfAll`.

`BagOfAll(F(_), B)` takes an operator argument, and its body calls the
recursive `LOCAL Sum`. The Bags profile's primitive signature admits only
expression arguments, and the collection lowering does not lower `Sum`, so
the call cannot be an ordinary primitive. `check` instead admits a root
definition whose result is the call itself. It binds the call to the resolved
pinned declaration ID with its exact slots, lowers the bag operand with the
Bags profile, and applies the actual to one fresh witness for the key `d`,
using the actual's own lexical context. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll

open Resolution Data.Tagged

universe u

@[expose] public section

/-- `BagOfAll`, unit 12 of the pinned `Bags` module. -/
def standardId : BindingId := .declared ⟨bagsId, [.unit 12]⟩

abbrev Expr := Term signature .collections

inductive Diagnostic where
  | lowering (error : DataElab.Diagnostic)
  | levels (error : Levels.Diagnostic)
  | expectedCall (site : Site)
  | wrongOrigin (site : Site) (actual : BindingId)
  | unsupportedActual (site : Site)
  | notClosedState (site : Site)
  deriving Repr

/-- A checked `BagOfAll` call. The bag operand is closed. The actual has one
free witness for the key `d` and uses the same caller valuation as the bag. -/
structure CheckedCall where
  private mk ::
  site : Site
  bag : Expr
  keySlot : Nat
  map : Expr
  bagScope : bag.isWellFormed [] = true
  mapScope : map.isWellFormed [keySlot] = true

end

private def lowerCall (registry : CheckedRegistry) (fuel : Nat) (locals : Context signature .collections)
    (site : Site) (body : Surface.Expr) : LowerM (Site × Expr × Nat × Expr) := do
  match fuel with
  | 0 => fail site .expansionLimit
  | remaining + 1 =>
    if let .letIn declarations result := body then
      return ← lowerCall registry remaining
        (← lowerLetContext registry [] locals site declarations) (site.child .body) result
    let .ref (.operator _) [actual, .expr bag] [] := body | fail site .invalidExpansion
    let profile : Lowering signature .collections := { parsedPrimitive := bindPrimitive }
    let descend := lowerWith registry .collections profile false false remaining []
    let visit : Visit signature .collections := fun context origin expr =>
      descend context origin (.expression expr)
    let bag ← visit locals (site.child (.argument 1)) bag
    let argSite := site.child (.argument 0)
    let slot ← freshWitness
    let args := [.expression (.witness slot)]
    let map ← match ← lowerActual registry visit locals argSite (.operator 1) actual with
      | .closure home body captured => applyClosure visit home body captured args
      | .named binding => descend [] argSite (.invoke binding args)
      | _ => fail argSite .invalidExpansion
    if let some prime := bag.firstPrime.orElse (fun _ => map.firstPrime) then
      fail prime .primeRequiresLevels
    return (site, bag, slot, map)

private def callSite (site : Site) : Surface.Expr → Site × Surface.Expr
  | .letIn _ body => callSite (site.child .body) body
  | body => (site, body)

/-- Check a root-module definition in a registry from `Bags.resolve`, whose
standards the caller attests as `Bags.Standards` requires.

The definition's result, under ordinary LET definitions, must be an
unqualified call whose resolved target is `standardId`, an operator with the
slots `[.operator 1, .expression]`. A same-named declaration of the caller or
of another module named `Bags` fails with `wrongOrigin`. The actual must be a
unary LAMBDA or a bare operator name, and the definition must be closed and at
most state level. The bag operand lowers as `Checked.lowerState` lowers. The
actual's body lowers in its own lexical context with one fresh witness for its
parameter, so the pinned body's bound `d` and `e` capture nothing in it. -/
public def check (checked : Checked) (unit maxDepth : Nat) : Except Diagnostic CheckedCall := do
  let registry := checked.registry
  let id : BindingId := .declared ⟨registry.root, [.unit unit]⟩
  let (home, body) ← (definitionBody registry id).mapError .lowering
  let (site, call) := callSite (home.child .body) body
  let .ref (.operator _) [actual, .expr _] [] := call | throw (.expectedCall site)
  let (target, _) ← ((useBinding registry site .application).run 0).mapError .lowering
  unless target.id == standardId && target.kind == .operator &&
      target.slots == [.operator 1, .expression] do
    throw (.wrongOrigin site target.id)
  match actual with
  | .lambda [_] _ | .expr (.ref (.operator (.ident _)) [] []) => pure ()
  | _ => throw (.unsupportedActual (site.child (.argument 0)))
  let levels ← (Levels.check registry []).mapError .levels
  let some summary := levels.operatorAt id | throw (.notClosedState site)
  unless summary.parameters.isEmpty && summary.result.floor.atMost .state &&
      summary.result.dependencies.isEmpty && summary.requirements.isEmpty do
    throw (.notClosedState site)
  let ((origin, bag, slot, map), _) ←
    ((lowerCall registry maxDepth [] (home.child .body) body).run 0).mapError .lowering
  if h : bag.isWellFormed [] = true ∧ map.isWellFormed [slot] = true then
    return ⟨origin, bag, slot, map, h.1, h.2⟩
  else throw (.lowering ⟨origin, .invalidExpansion⟩)

@[expose] public noncomputable def CheckedCall.evalBag (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u}) (invalid : BagPolicy.{u})
    (valuation : Valuation Value.{u}) : Value.{u} :=
  call.bag.eval (policy.collectionOperations collection) policy.booleans (external policy invalid)
    valuation (fun _ => .set .empty)

/-- The actual applied to one key. -/
@[expose] public noncomputable def CheckedCall.evalMap (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u}) (invalid : BagPolicy.{u})
    (valuation : Valuation Value.{u}) (key : Value.{u}) : Value.{u} :=
  call.map.eval (policy.collectionOperations collection) policy.booleans (external policy invalid)
    valuation (fun slot => if slot = call.keySlot then key else .set .empty)

/-- Evaluate the bag operand once and push it forward along the actual.
Operands outside the guarded domain, a bag with a finite domain, return `none`. -/
@[expose] public noncomputable def CheckedCall.eval (call : CheckedCall)
    (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u}) (invalid : BagPolicy.{u})
    (valuation : Valuation Value.{u}) : Option Value.{u} :=
  Value.bagOfAll (call.evalMap policy collection invalid valuation)
    (call.evalBag policy collection invalid valuation)

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll
