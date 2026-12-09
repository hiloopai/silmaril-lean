module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Bags.Defs

/-! Closed state expressions that use certified `BagOfAll` results.

`Bags.BagOfAll.check` admits a pinned `BagOfAll` call only as a definition's
result. `compose` is an opt-in selection that admits the call anywhere in a
closed state expression, for example `CopiesIn(1, BagOfAll(F, B))`,
`BagCardinality(BagOfAll(F, B))`, `BagOfAll(G, BagOfAll(F, B))` or
`BagOfAll(F, B) \sqsubseteq C`. `Checked.lowerState` is unchanged: it still
fails at `LOCAL Sum` on any expression that reaches `BagOfAll`.

The selection runs the ordinary level-checked state lowering
(`Endpoints.lowerStateIn` with the Bags profile) with one extra call rule.
A call whose resolved binding is exactly `standardId`, with the slots
`[.operator 1, .expression]`, lowers its bag operand in the caller's scope and
applies its operator actual to one fresh witness, in the actual's own lexical
context, as `check` does. Every other binding, including same-named
declarations of the caller or of another module named `Bags`, keeps the
ordinary lowering.

Each such call becomes a *hole*: its operand and actual are stored apart from
the enclosing expression, which reads the call's result from the hole's witness
slot. A hole may read the results of earlier holes, so nested calls compose,
but no binder of the enclosing expression: an operand or actual that depends on
a bound variable fails with `boundOperand`. `Composite.eval` evaluates the
holes in order with `Value.bagOfAll`, and gives `none` as soon as one operand
is outside the guarded domain, a bag with a finite domain. This guard is
strict: a hole in an `IF` branch that is not taken still has to be defined.
`Composite.evalSelected` tries every hole without failing, then requires only
the holes read by the conditions of the result's outer `IF` chain and the
branches they select. No
off-domain call is replaced by a policy value. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll

open Resolution Data.Tagged

universe u

@[expose] public section

/-- The Bags signature with `standardId` admitted at arity 2. Only the
lowering of `compose` uses it, to mark calls before they become holes. -/
def markerSignature : ExternalSignature := fun id =>
  if id = standardId then some 2 else signature id

theorem markerSignature_standardId : markerSignature standardId = some 2 := by simp [markerSignature]

/-- One certified call. `slot` is the fresh witness of the actual's parameter
inside `map`, and the witness that later holes and the result read for the
call's value. `site` is the call site. -/
structure Hole where
  site : Site
  bag : Expr
  slot : Nat
  map : Expr

/-- Each hole's operand reads only the slots of earlier holes, and its actual
additionally its own parameter. The hole slots are distinct. -/
def holesScoped : List Nat → List Hole → Bool
  | _, [] => true
  | scope, hole :: rest =>
    !scope.contains hole.slot && hole.bag.isWellFormed scope &&
      hole.map.isWellFormed (hole.slot :: scope) && holesScoped (hole.slot :: scope) rest

/-- A closed state expression whose certified `BagOfAll` calls are holes. -/
structure Composite where
  private mk ::
  holes : List Hole
  result : Expr
  holesScope : holesScoped [] holes = true
  resultScope : result.isWellFormed (holes.map Hole.slot) = true

inductive ComposeDiagnostic where
  | endpoint (error : Endpoints.Diagnostic)
  /-- The operand or the actual of the call reads a binder of the enclosing
  expression, so the call has no single value. -/
  | boundOperand (site : Site)
  /-- An external other than a marked call, or a malformed marker. The
  lowering never produces one. -/
  | unexpectedExternal (id : BindingId)
  | unscoped
  deriving Repr, Inhabited

end

private def callArity (site : Site) (binding : Binding) : LowerM Unit := do
  unless binding.kind == .operator && binding.slots == [.operator 1, .expression] do
    fail site (.invalidApplication binding.id)

/-- The call rule of `compose`. It marks a call of the exact pinned declaration
as `.external standardId 2 [bag, .function slot {} map]`. The marker's
function node only carries the witness slot and the applied actual: it is
never evaluated, since `compose` replaces every marker with a hole. A named
actual must be a unary operator. -/
private def markCall (site : Site) (binding : Binding)
    (args : List (Local markerSignature .collections))
    (apply : Site → Local markerSignature .collections → List (Local markerSignature .collections) →
      LowerM (Term markerSignature .collections)) :
    Option (LowerM (Term markerSignature .collections)) :=
  if binding.id = standardId then some do
    callArity site binding
    let [operator, .expression bag] := args | fail site (.invalidApplication binding.id)
    let argSite := site.child (.argument 0)
    if let .named target := operator then
      unless target.slots == [.expression] do fail argSite (.invalidApplication target.id)
    let slot ← freshWitness
    let map ← apply argSite operator [.expression (.witness slot)]
    return .external standardId 2 markerSignature_standardId
      [bag, .function rfl site (.declared argSite) slot (.enum []) map]
  else none

private abbrev ExtractM := StateT (Array Hole) (Except ComposeDiagnostic)

private instance {signature : ExternalSignature} {fragment : Fragment} :
    Inhabited (Term signature fragment) := ⟨.numeral 0⟩

/-- Rebuild a term bottom-up, replacing each external application by `f` of
its rebuilt arguments. -/
private partial def mapExternals {source target : ExternalSignature} {fragment : Fragment}
    (f : (id : BindingId) → (arity : Nat) → source id = some arity →
      List (Term target fragment) → ExtractM (Term target fragment)) :
    Term source fragment → ExtractM (Term target fragment)
  | .rigid id => pure (.rigid id)
  | .flexible id => pure (.flexible id)
  | .witness slot => pure (.witness slot)
  | .prime site operand => return .prime site (← mapExternals f operand)
  | .numeral value => pure (.numeral value)
  | .boolean value => pure (.boolean value)
  | .booleanSet => pure .booleanSet
  | .eq negated l r => return .eq negated (← mapExternals f l) (← mapExternals f r)
  | .mem negated e s => return .mem negated (← mapExternals f e) (← mapExternals f s)
  | .not arg => return .not (← mapExternals f arg)
  | .logic op l r => return .logic op (← mapExternals f l) (← mapExternals f r)
  | .junction kind args => return .junction kind (← args.mapM (mapExternals f))
  | .ite c y n => return .ite (← mapExternals f c) (← mapExternals f y) (← mapExternals f n)
  | .cases arms other =>
    return .cases (← arms.mapM fun (g, r) => return (← mapExternals f g, ← mapExternals f r))
      (← other.mapM (mapExternals f))
  | .enum items => return .enum (← items.mapM (mapExternals f))
  | .setUnion e l r => return .setUnion e (← mapExternals f l) (← mapExternals f r)
  | .setInter e l r => return .setInter e (← mapExternals f l) (← mapExternals f r)
  | .setDiff e l r => return .setDiff e (← mapExternals f l) (← mapExternals f r)
  | .subsetEq e l r => return .subsetEq e (← mapExternals f l) (← mapExternals f r)
  | .powerset e arg => return .powerset e (← mapExternals f arg)
  | .sUnion e arg => return .sUnion e (← mapExternals f arg)
  | .cartesian e factors => return .cartesian e (← factors.mapM (mapExternals f))
  | .filter slot bound body => return .filter slot (← mapExternals f bound) (← mapExternals f body)
  | .image slot bound body => return .image slot (← mapExternals f bound) (← mapExternals f body)
  | .quant kind slot bound body =>
    return .quant kind slot (← bound.mapM (mapExternals f)) (← mapExternals f body)
  | .choose slot bound body => return .choose slot (← bound.mapM (mapExternals f)) (← mapExternals f body)
  | .chooseTuple e slots bound body =>
    return .chooseTuple e slots (← bound.mapM (mapExternals f)) (← mapExternals f body)
  | .bounded e kind groups body =>
    return .bounded e kind (← groups.mapM fun (patterns, domain) => return (patterns, ← mapExternals f domain))
      (← mapExternals f body)
  | .function e site binder slot bound body =>
    return .function e site binder slot (← mapExternals f bound) (← mapExternals f body)
  | .functionSet e site domain range =>
    return .functionSet e site (← mapExternals f domain) (← mapExternals f range)
  | .record e site fields =>
    return .record e site (← fields.mapM fun (name, value) => return (name, ← mapExternals f value))
  | .recordSet e site fields =>
    return .recordSet e site (← fields.mapM fun (name, value) => return (name, ← mapExternals f value))
  | .graphDomain e arg => return .graphDomain e (← mapExternals f arg)
  | .index e fn key => return .index e (← mapExternals f fn) (← mapExternals f key)
  | .tuple e items => return .tuple e (← items.mapM (mapExternals f))
  | .string e value => pure (.string e value)
  | .except e base clauses =>
    return .except e (← mapExternals f base) (← clauses.mapM fun (slot, keys, body) =>
      return (slot, ← keys.mapM (mapExternals f), ← mapExternals f body))
  | .oldValue e slot => pure (.oldValue e slot)
  | .external id arity admitted args => do f id arity admitted (← args.mapM (mapExternals f))

/-- Replace a marked call, whose arguments are already rebuilt, by a hole. Its
operand and actual may read only earlier holes. Further occurrences of the
same lowered call read the same hole. -/
private def toHole (id : BindingId) (arity : Nat) (_ : markerSignature id = some arity)
    (args : List Expr) : ExtractM Expr := do
  if id = standardId then
    let [bag, .function _ site _ slot _ map] := args | throw (.unexpectedExternal id)
    let holes ← get
    -- An expression actual is substituted wherever its formal occurs, so one
    -- lowered call can occur several times. Its fresh slot identifies it.
    if let some hole := holes.find? (·.slot == slot) then
      unless reprStr hole.bag == reprStr bag && reprStr hole.map == reprStr map do
        throw (.unexpectedExternal id)
      return .witness slot
    let scope := holes.toList.map Hole.slot
    unless bag.isWellFormed scope && map.isWellFormed (slot :: scope) do throw (.boundOperand site)
    modify (·.push ⟨site, bag, slot, map⟩)
    return .witness slot
  else if admitted : signature id = some arity then
    return .external id arity admitted args
  else throw (.unexpectedExternal id)

/-- Select a closed state expression, the definition `id` of a registry from
`Bags.resolve`, and certify every call of the pinned `BagOfAll` in it as a
hole. The standards are attested by the caller as `Bags.Standards` requires.
Levels, closedness and primes are checked as `Checked.lowerState` checks them.
Other source operators lower as in `Checked.lowerState`. -/
public def compose (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except ComposeDiagnostic Composite := do
  let profile : Lowering markerSignature .collections :=
    { parsedPrimitive := bindPrimitive, operatorCall := markCall }
  let expression ← (Endpoints.lowerStateIn checked.registry [] markerSignature .collections maxDepth id
    profile).mapError .endpoint
  let (result, holes) ← (mapExternals toHole expression.term).run #[]
  if h : holesScoped [] holes.toList = true ∧ result.isWellFormed (holes.toList.map Hole.slot) = true then
    return ⟨holes.toList, result, h.1, h.2⟩
  else throw .unscoped

@[expose] public section

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

/-- A term under the Bags interpretation, at one witness assignment. -/
noncomputable def evalExpr (term : Expr) (witnesses : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy invalid)
    valuation witnesses

/-- The value of one hole, given the values of earlier holes: `Value.bagOfAll`
of the actual, applied at the parameter slot, and of the operand. -/
noncomputable def Hole.value (hole : Hole) (witnesses : Nat → Value.{u}) : Option Value.{u} :=
  Value.bagOfAll (fun key => evalExpr policy collection invalid valuation hole.map
      (withWitness witnesses hole.slot key))
    (evalExpr policy collection invalid valuation hole.bag witnesses)

/-- Assign each hole's value to its slot in order, or `none` at the first
hole outside the guarded domain. -/
noncomputable def evalHoles : (Nat → Value.{u}) → List Hole → Option (Nat → Value.{u})
  | witnesses, [] => some witnesses
  | witnesses, hole :: rest =>
    (hole.value policy collection invalid valuation witnesses).bind fun value =>
      evalHoles (withWitness witnesses hole.slot value) rest

/-- The expression's value when every certified call is defined, and `none` otherwise. -/
noncomputable def Composite.eval (composite : Composite) : Option Value.{u} :=
  (evalHoles policy collection invalid valuation (fun _ => .set .empty) composite.holes).map
    (evalExpr policy collection invalid valuation composite.result)

/-! ### Selected-branch evaluation

`Composite.eval` needs every hole. `Composite.evalSelected` first tries every
hole, in both branches, and leaves the undefined ones unassigned. Then it
evaluates the result's outer `IF` chain: the condition first, then only the
branch it selects, which must read assigned holes alone. Every hole is still
extracted and scope checked by `compose`; only the requirement is per branch.
No theorem relates this to TLC in general. -/

/-- Assign, in order, every hole whose operand and actual read only assigned
slots and whose operand is in the guarded domain. Any other hole is left
unassigned, and so is every later hole that reads it. The list names the
assigned slots, latest first. -/
noncomputable def assignHoles : (Nat → Value.{u}) → List Nat → List Hole → (Nat → Value.{u}) × List Nat
  | witnesses, assigned, [] => (witnesses, assigned)
  | witnesses, assigned, hole :: rest =>
    if hole.bag.isWellFormed assigned && hole.map.isWellFormed (hole.slot :: assigned) then
      match hole.value policy collection invalid valuation witnesses with
      | some value => assignHoles (withWitness witnesses hole.slot value) (hole.slot :: assigned) rest
      | none => assignHoles witnesses assigned rest
    else assignHoles witnesses assigned rest

open Classical in
/-- The value of a term whose outer `IF`s select their branch first. At an
`.ite`, the condition is evaluated this way and must be a Boolean; then only
the selected branch is. Any other term has its value when it reads only
assigned slots, and `none` otherwise. -/
noncomputable def selectBranch (witnesses : Nat → Value.{u}) (assigned : List Nat) : Expr → Option Value.{u}
  | .ite condition yes no =>
    (selectBranch witnesses assigned condition).bind fun value =>
      if policy.booleans.IsBoolean value then
        if policy.booleans.holds value then selectBranch witnesses assigned yes
        else selectBranch witnesses assigned no
      else none
  | term => if term.isWellFormed assigned then some (evalExpr policy collection invalid valuation term witnesses)
    else none

/-- The expression's value when the conditions of its outer `IF` chain and the
selected branch are defined, and `none` otherwise. A hole that only a branch
not taken reads may be outside the guarded domain. -/
noncomputable def Composite.evalSelected (composite : Composite) : Option Value.{u} :=
  let (witnesses, assigned) := assignHoles policy collection invalid valuation (fun _ => .set .empty) []
    composite.holes
  selectBranch policy collection invalid valuation witnesses assigned composite.result

end

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll
