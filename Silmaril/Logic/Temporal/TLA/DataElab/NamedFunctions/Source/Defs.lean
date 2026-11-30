module

public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs

/-! A source profile for the local predecessor function used by WriteThroughCache.vmem. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source

open Resolution Data.Tagged

universe u

@[expose] public section

abbrev Expr := Term Sequences.signature .collections

def rangeId : BindingId := .declared ⟨Sequences.naturalsId, [.member 3]⟩
def subId : BindingId := .declared ⟨Sequences.naturalsId, [.member 4]⟩
def lenId : BindingId := .declared ⟨Sequences.sequencesId, [.member 1]⟩

/-- Identities and slots of the admitted LET after ordinary collection lowering.
The corresponding term describes every recursive use and its positive-key guard. -/
structure Predecessor where
  site : Site
  self : Nat
  index : Nat
  old : Nat
  queue : BindingId
  base : BindingId
  index_ne_self : index ≠ self
  index_ne_old : index ≠ old
  deriving Repr

def Predecessor.binder (p : Predecessor) : BindingId :=
  .declared ((p.site.child (.bound 0)).child (.binder 0))

/-- The three resolved primitive declarations used by the predecessor equation. -/
structure PredecessorOperators (signature : ExternalSignature) where
  len : BindingId
  range : BindingId
  sub : BindingId
  lenArity : signature len = some 1
  rangeArity : signature range = some 2
  subArity : signature sub = some 2

def signatureOperators : PredecessorOperators Sequences.signature :=
  ⟨lenId, rangeId, subId, by decide, by decide, by decide⟩

theorem parsedLen : Sequences.parsedOperatorAt Sequences.parsedLenId = some (.inr .len) := by
  simp [Sequences.parsedOperatorAt]

theorem parsedRange : Sequences.parsedOperatorAt (.declared ⟨Sequences.naturalsId, [.unit 11]⟩) =
    some (.inl .interval) := by
  simp [Sequences.parsedOperatorAt, Sequences.parsedLenId, Sequences.parsedNumericAt, List.lookup]

theorem parsedSub : Sequences.parsedOperatorAt (.declared ⟨Sequences.naturalsId, [.unit 2]⟩) =
    some (.inl .sub) := by
  simp [Sequences.parsedOperatorAt, Sequences.parsedLenId, Sequences.parsedNumericAt, List.lookup,
    Sequences.naturalsId, Sequences.sequencesId, Sequences.revision]

def parsedOperators (additional : ExternalSignature) :
    PredecessorOperators (Sequences.parsedSignature additional) :=
  ⟨Sequences.parsedLenId, .declared ⟨Sequences.naturalsId, [.unit 11]⟩,
    .declared ⟨Sequences.naturalsId, [.unit 2]⟩,
    Sequences.parsedSignature_eq additional parsedLen,
    Sequences.parsedSignature_eq additional parsedRange,
    Sequences.parsedSignature_eq additional parsedSub⟩

namespace Predecessor

variable {signature : ExternalSignature} (p : Predecessor) (ops : PredecessorOperators signature)

def lenWith : Term signature .collections :=
  .external ops.len 1 ops.lenArity [.flexible p.queue]

def boundWith : Term signature .collections :=
  .external ops.range 2 ops.rangeArity [.numeral 0, p.lenWith ops]

def previousWith : Term signature .collections :=
  .index rfl (.witness p.self) (.external ops.sub 2 ops.subArity [.witness p.index, .numeral 1])

def fieldWith (p : Predecessor) (field : String) : Term signature .collections :=
  .index rfl (.index rfl (.index rfl (.flexible p.queue) (.witness p.index)) (.numeral 2))
    (.string rfl field)

def bodyWith : Term signature .collections :=
  let field := p.fieldWith (signature := signature)
  .ite (.eq false (.witness p.index) (.numeral 0)) (.flexible p.base)
    (.ite (.eq false (field "op") (.string rfl "Rd")) (p.previousWith ops)
      (.except rfl (p.previousWith ops) [(p.old, [field "adr"], field "val")]))

def functionWith : Term signature .collections :=
  .function rfl p.site p.binder p.index (p.boundWith ops) (p.bodyWith ops)

def termWith : Term signature .collections :=
  .index rfl (.choose p.self none (.eq false (.witness p.self) (p.functionWith ops))) (p.lenWith ops)

abbrev field := p.fieldWith (signature := Sequences.signature)
abbrev len := p.lenWith signatureOperators
abbrev bound := p.boundWith signatureOperators
abbrev previous := p.previousWith signatureOperators
abbrev body := p.bodyWith signatureOperators
abbrev function := p.functionWith signatureOperators
abbrev term := p.termWith signatureOperators

end Predecessor

/-- The admitted syntax is tied to the actual expanded term by an equality proof.
Every recursive call is at index minus one and is guarded by the zero test. -/
structure CheckedVMem where
  private mk ::
  term : Expr
  wellFormed : term.isWellFormed [] = true
  predecessor : Predecessor
  shape : term = predecessor.term

/-- A closed two-endpoint expansion in the predecessor data profile. -/
structure CheckedAction where
  private mk ::
  term : Expr
  wellFormed : term.isWellFormed [] = true

inductive Diagnostic where
  | resolution (error : Resolution.Diagnostic)
  | levels (error : Levels.Diagnostic)
  | lowering (error : DataElab.Diagnostic)
  | unsupportedPredecessor (site : Site)
  | notClosedAction (site : Site)
  deriving Repr

end

private def certify {signature : ExternalSignature} (ops : PredecessorOperators signature)
    (term : Term signature .collections) : Option { p : Predecessor // term = p.termWith ops } :=
  match term with
  | .index _ (.choose self none (.eq false (.witness self') (.function _ site binder index
      (.external range 2 _ [.numeral 0, .external boundLen 1 _ [.flexible boundQueue]])
      (.ite (.eq false (.witness zeroIndex) (.numeral 0)) (.flexible base)
        (.ite (.eq false
            (.index _ (.index _ (.index _ (.flexible opQueue) (.witness opIndex)) (.numeral 2))
              (.string _ "op"))
            (.string _ "Rd"))
          (.index _ (.witness readSelf) (.external readSub 2 _ [.witness readIndex, .numeral 1]))
          (.except _ (.index _ (.witness writeSelf)
              (.external writeSub 2 _ [.witness writeIndex, .numeral 1]))
            [(old,
              [.index _ (.index _ (.index _ (.flexible adrQueue) (.witness adrIndex)) (.numeral 2))
                (.string _ "adr")],
              .index _ (.index _ (.index _ (.flexible valQueue) (.witness valIndex)) (.numeral 2))
                (.string _ "val"))]))))))
      (.external resultLen 1 _ [.flexible queue]) => do
    if slots : index ≠ self ∧ index ≠ old then
      if evidence : self' = self ∧
          binder = .declared ((site.child (.bound 0)).child (.binder 0)) ∧ range = ops.range ∧
          boundLen = ops.len ∧ resultLen = ops.len ∧ readSub = ops.sub ∧ writeSub = ops.sub ∧
          boundQueue = queue ∧ opQueue = queue ∧ adrQueue = queue ∧ valQueue = queue ∧
          readSelf = self ∧ writeSelf = self ∧ zeroIndex = index ∧ opIndex = index ∧
          readIndex = index ∧ writeIndex = index ∧ adrIndex = index ∧ valIndex = index then
        return ⟨⟨site, self, index, old, queue, base, slots.1, slots.2⟩, by
          rcases evidence with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl⟩
      else none
    else none
  | _ => none

private def lowerLet {signature : ExternalSignature} (registry : CheckedRegistry)
    (visit : Visit signature .collections) (locals : Context signature .collections) (site : Site)
    (bounds : List Surface.Bound) (body result : Surface.Expr) :
    LowerM (Term signature .collections) := do
  let decl := site.child (.letDecl 0)
  let some binding := registry.findBinding (.declared decl) | fail decl .invalidExpansion
  unless binding.kind = .namedFunction do fail decl .invalidExpansion
  let slot ← freshWitness
  let rhs ← lowerFunction registry visit ((binding.id, .expression (.witness slot)) :: locals)
    decl rfl bounds body
  let value := Term.choose slot none (.eq false (.witness slot) rhs)
  visit ((binding.id, .expression value) :: locals) (site.child .body) result

private def checkBody (registry : CheckedRegistry) (levels : Levels.CheckedLevels)
    (maxDepth : Nat) (id : BindingId) : Except Diagnostic CheckedVMem := do
  let (home, expression) ← (definitionBody registry id).mapError .lowering
  let site := home.child .body
  let some summary := levels.operatorAt id | throw (.unsupportedPredecessor site)
  unless summary.result.floor.atMost .state && summary.result.dependencies.isEmpty &&
      summary.requirements.isEmpty do
    throw (.unsupportedPredecessor site)
  let .letIn [.definition (.function _ _ bounds body)] result := expression
    | throw (.unsupportedPredecessor site)
  let visit : Visit Sequences.signature .collections := fun locals origin expr =>
    lower registry .collections false false maxDepth [] locals origin (.expression expr)
  let (term, _) ← ((lowerLet registry visit [] site bounds body result).run 0).mapError .lowering
  let some ⟨p, shape⟩ := certify signatureOperators term | throw (.unsupportedPredecessor site)
  if wellFormed : term.isWellFormed [] = true then
    return ⟨term, wellFormed, p, shape⟩
  else throw (.lowering ⟨site, .invalidExpansion⟩)

private def externalLevels (registry : CheckedRegistry) : Levels.ExternalLevels :=
  Sequences.levels.filter fun (id, _) => (registry.findBinding id).isSome

/-- Check a nullary source operator in a fully resolved module with the pinned
standard signatures. Its complete body must fit the certified state form. -/
public def check (source : Surface.Module) (root : ModuleId) (imports : ImportMap)
    (maxDepth : Nat) (name : Name) : Except Diagnostic CheckedVMem := do
  let registry ← (resolveWith .namedFunctionSyntax
    ((root, .parsed source imports) :: Sequences.inputs) root).mapError .resolution
  let levels ← (Levels.check registry (externalLevels registry)).mapError .levels
  let some binding := (registry.moduleAt root).bind (·.bindingAt name)
    | throw (.unsupportedPredecessor ⟨root, []⟩)
  checkBody registry levels maxDepth binding.id

/-- Select the root operator at its original unit index with the pinned
standard signatures and any additional imports supplied by the caller. -/
public def checkSelected (inputs : Registry) (root : ModuleId) (unit maxDepth : Nat) :
    Except Diagnostic CheckedVMem := do
  let registry ← (resolveOperatorWith .namedFunctionSyntax (inputs ++ Sequences.inputs) root
    unit).mapError .resolution
  let levels ← (Levels.checkSelectedOperator registry (externalLevels registry)).mapError .levels
  checkBody registry levels maxDepth (.declared ⟨root, [.unit unit]⟩)

-- Link the available numeric primitives by their resolved pinned source IDs.
-- Other source operators, including Tail, expand through their parsed bodies.
private def parsedNumerics : Context Sequences.signature .collections :=
  [(0, 0), (5, 1), (7, 2), (11, 3), (2, 4), (6, 5), (1, 6)].map fun (unit, member) =>
    (.declared ⟨Sequences.naturalsId, [.unit unit]⟩,
      .primitive (.declared ⟨Sequences.naturalsId, [.member member]⟩))

private def lowerCertifiedLet {signature : ExternalSignature} (registry : CheckedRegistry)
    (ops : PredecessorOperators signature) : LowerNamedLet signature .collections :=
  fun visit locals site bounds rhs result => do
    let term ← lowerLet registry visit (locals ++ [(Sequences.parsedLenId, .primitive ops.len)])
      site bounds rhs result
    unless (certify ops term).isSome do fail site (.unsupported .letDeclaration)
    return term

private def parsedLowering (registry : CheckedRegistry) (additional : ExternalSignature) :
    Lowering (Sequences.parsedSignature additional) .collections where
  namedLet := lowerCertifiedLet registry (parsedOperators additional)
  parsedPrimitive := fun id => (Sequences.parsedNumericAt id).isSome

private def lowerActionExpression (registry : CheckedRegistry) (maxDepth : Nat) :=
  lowerWith registry .collections { namedLet := lowerCertifiedLet registry signatureOperators }
    true false maxDepth parsedNumerics

/-- Expand a closed data action with the same named LET as `checkSelected`.
The full registry is checked first, including module-level instances. This
selector links the admitted numeric operators and expands unqualified data
calls. The reserved parsed standard module IDs must identify the pinned
`Sequences.revision` sources. The LET allocates witnesses in the caller's
scope, so prime shifts its state reads with the rest of the operand. -/
public def lowerActionData (registry : CheckedRegistry) (maxDepth : Nat) (id : BindingId) :
    Except Diagnostic CheckedAction := do
  let (home, body) ← (definitionBody registry id).mapError .lowering
  let site := home.child .body
  let levels ← (Levels.check registry).mapError .levels
  let some summary := levels.operatorAt id | throw (.notClosedAction site)
  unless summary.result.floor.atMost .action && summary.parameters.isEmpty && summary.result.dependencies.isEmpty &&
      summary.requirements.isEmpty do
    throw (.notClosedAction site)
  let (term, _) ← ((lowerActionExpression registry maxDepth [] site (.expression body)).run 0)
    |>.mapError .lowering
  if wellFormed : term.isWellFormed [] = true then
    return ⟨term, wellFormed⟩
  else throw (.lowering ⟨site, .invalidExpansion⟩)

@[expose] public noncomputable def CheckedAction.eval (action : CheckedAction)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (sequence : SequencePolicy.{u}) (graph : Unspecified.{u})
    (endpoints : Endpoints.EndpointValuation Value.{u}) : Value.{u} :=
  action.term.eval (policy.collectionOperations invalid graph) policy.booleans
    (Sequences.external policy sequence) ⟨endpoints.rigid, endpoints.source⟩
    (fun _ => .set .empty) endpoints.target

/-- Interpret the admitted term using ordinary collection evaluation, including the
anonymous constructor, CHOOSE, and the final application. -/
@[expose] public noncomputable def CheckedVMem.eval (checked : CheckedVMem)
    (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (sequence : SequencePolicy.{u}) (graph : Unspecified.{u})
    (endpoints : Endpoints.EndpointValuation Value.{u}) : Value.{u} :=
  checked.term.eval (policy.collectionOperations invalid graph) policy.booleans
    (Sequences.external policy sequence) ⟨endpoints.rigid, endpoints.source⟩
    (fun _ => .set .empty) endpoints.target

end Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source
