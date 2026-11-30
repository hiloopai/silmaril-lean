module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged
public import Lean
public meta import Lean
meta import all Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

open Silmaril.Logic.Temporal.TLA Resolution DataElab Temporal Data.Tagged

private meta abbrev interfaceConstant (i : Nat) : BindingId :=
  .declared ⟨"MemoryInterface", [.unit 1, .member i]⟩

private meta abbrev memInt : BindingId := .declared ⟨"MemoryInterface", [.unit 0, .member 0]⟩
private def visible : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩

private meta abbrev signature : ExternalSignature := fun id =>
  if id = interfaceConstant 0 ∨ id = interfaceConstant 1 then some 4 else none

private abbrev CheckedForm := Form signature .collections
private abbrev CheckedTerm := Term signature .collections

private def memoryCoordinate (i : Nat) : BindingId := .declared ⟨"Memory", [.unit 1, .body, .binder i]⟩

private meta def internalMemoryCoordinate (i : Nat) : BindingId :=
  .declared ⟨"InternalMemory", [.unit 0, .member i]⟩

private meta def cacheCoordinate (i : Nat) : BindingId :=
  .declared ⟨"WriteThroughCache", [.unit 0, .member i]⟩

private meta abbrev cacheInitSite : Site := ⟨"WriteThroughCache", [.unit 4]⟩

meta section

open Lean

private def parse (name text : String) (imports : ImportMap := []) : Except String (ModuleId × ModuleInput) := do
  let source ← (Surface.Parser.parseModule text).mapError reprStr
  unless source.name == name do throw s!"expected module {name}, got {source.name}"
  return (name, .parsed source imports)

private def resolveGraph (inputs : Registry) (root : ModuleId) : Except String CheckedRegistry :=
  (resolveWith .instanceSyntax inputs root).mapError reprStr

private def selected (registry : CheckedRegistry) (id : BindingId) : Except String CheckedForm := do
  let checked ← (lowerFormula registry [] signature 96 id .collections).mapError reprStr
  return checked.form

private def memoryGraph (dir : System.FilePath) : IO CheckedRegistry := do
  let root := "MemoryHost"
  let imports : ImportMap := [("MemoryInterface", "MemoryInterface"),
    ("InternalMemory", "InternalMemory"), ("Memory", "Memory")]
  let inputs ← ["MemoryInterface", "InternalMemory", "Memory", root].mapM fun name => do
    let text ← IO.FS.readFile (dir / (name ++ ".tla"))
    IO.ofExcept (parse name text imports)
  IO.ofExcept (resolveGraph inputs root)

private def cacheGraph (dir : System.FilePath) : IO CheckedRegistry := do
  let root := cacheInitSite.moduleId
  let edges := [(root, ["Naturals", "Sequences", "MemoryInterface", "InternalMemory", "Memory"]),
    ("Naturals", []), ("Sequences", ["Naturals"]), ("MemoryInterface", []),
    ("InternalMemory", ["MemoryInterface"]), ("Memory", ["MemoryInterface", "InternalMemory"])]
  let inputs ← edges.mapM fun (name, imports) => do
    let raw ← IO.FS.readFile (dir / (name ++ ".tla"))
    IO.ofExcept (parse name raw (imports.map fun n => (n, n)))
  let registry ← IO.ofExcept ((resolveWith .namedFunctionInstanceSyntax inputs root).mapError reprStr)
  unless registry.modules.length == inputs.length &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throw (IO.userError "expected all six intact parsed modules")
  return registry

private def checkCacheMember (registry : CheckedRegistry) (call : Site) (home : BindingId)
    (arity : Nat) : Except String InstancePlan := do
  let some (plan, member) := (registry.moduleAt call.moduleId).bind (·.referenceAt call.path) |>.bind
      (fun ref => registry.instanceMemberAt ref.target)
    | throw s!"missing M instance member at {reprStr call}"
  unless plan.site == ⟨cacheInitSite.moduleId, [.unit 3]⟩ && plan.target == "InternalMemory" &&
      plan.parameters.isEmpty && member.home == home && member.argumentCounts == [0, arity] do
    throw s!"unexpected M instance member at {reprStr call}"
  return plan

private def checkedCacheInit (registry : CheckedRegistry) : Except String CheckedForm := do
  let id := BindingId.declared cacheInitSite
  let some root := registry.moduleAt cacheInitSite.moduleId | throw "missing WriteThroughCache"
  unless (root.bindingAt (.ident "Init")).map (·.id) == some id do
    throw "expected Init at original unit 4"
  let levels ← (Levels.check registry).mapError reprStr
  let body := cacheInitSite.child .body
  unless levels.expressionAt body == some (.fixed .state) && (root.assumptionAt 2).isSome do
    throw "expected state-level Init and the original QLen assumption"
  let plan ← checkCacheMember registry (body.child (.operand 0)) (.declared ⟨"InternalMemory", [.unit 1]⟩) 0
  let some (.expression origin (.ref (.operator (.ident "wmem")) [] [])) :=
      plan.substitutions.lookup (internalMemoryCoordinate 0)
    | throw "expected the original mem <- wmem substitution"
  unless (root.referenceAt origin.path).map (·.target) == some (cacheCoordinate 0) do
    throw "expected wmem at its original flexible declaration"
  for i in [0, 1] do
    let sendOrReply := interfaceConstant i
    let some (.operatorBinding origin captured) := plan.substitutions.lookup sendOrReply
      | throw "missing captured MemoryInterface operator"
    unless origin == plan.site && captured == sendOrReply do
      throw "expected the inherited Send/Reply binding by identity"
  selected registry id

private def checkedCacheReq (registry : CheckedRegistry) : Except String (ScopedExpr signature .collections) := do
  let next := BindingId.declared ⟨cacheInitSite.moduleId, [.unit 16]⟩
  let spec := BindingId.declared ⟨cacheInitSite.moduleId, [.unit 17]⟩
  let predecessor : Site := ⟨cacheInitSite.moduleId, [.unit 12, .body, .letDecl 0]⟩
  let blocker := Temporal.Diagnostic.data ⟨predecessor, .unsupported .letDeclaration⟩
  let .error nextError := Temporal.lowerAction registry [] signature 96 next .collections
    | throw "expected the original Next to stop at the named function in vmem"
  let .error specError := lowerFormula registry [] signature 96 spec .collections
    | throw "expected the original Spec to stop at the named function in vmem"
  unless nextError == blocker && specError == blocker do
    throw s!"unexpected original Next/Spec blockers: {reprStr (nextError, specError)}"
  let (ctx, site, body) ← (Temporal.select registry [] signature next).mapError reprStr
  let .junction .disjunction (.rigidQuant .exists (.bounded [⟨.names ["p"], proc⟩])
      (.junction .disjunction (.infix (.symbol "\\/") req _ :: _)) :: _) := body
    | throw "expected Req(p) in the first disjunct under the original Proc bound"
  let quant := site.child (.operand 0)
  let group := quant.child (.bound 0)
  let call := ((quant.child .body).child (.operand 0)).child (.operand 0)
  let processor := BindingId.declared (group.child (.binder 0))
  unless ctx.target (group.child .domain) == some (interfaceConstant 3) &&
      ctx.target call == some (.declared ⟨cacheInitSite.moduleId, [.unit 7]⟩) &&
      ctx.target (call.child (.argument 0)) == some processor do
    throw "unexpected Proc, Req or processor declaration origin"
  let _ ← checkCacheMember registry ⟨cacheInitSite.moduleId, [.unit 7, .body, .operand 0]⟩
    (.declared ⟨"InternalMemory", [.unit 3]⟩) 1
  let (domain, nextSlot) ← (lowerDataWithSlots (signature := signature) (fragment := .collections)
      ctx {} 96 (group.child .domain) proc .state).mapError reprStr
  let .rigid id := domain.term | throw "expected the original Proc bound"
  unless id == interfaceConstant 3 do throw "unexpected lowered Proc bound"
  let ((locals, slots), nextSlot) ←
    ((bindRigidGroups registry [] [(group, ["p"], ())]).run nextSlot).mapError reprStr
  lowerData { ctx with allowInstances := true } { locals, slots := slots.map Prod.fst, nextSlot }
    96 call req .action |>.mapError reprStr

private def checkedMemorySpec (registry : CheckedRegistry) : Except String CheckedForm := do
  let id : BindingId := .declared ⟨"MemoryHost", [.unit 1]⟩
  let form ← ofExcept (selected registry id)
  let .flexQuant .exists mem (.flexQuant .exists ctl (.flexQuant .exists buf
      (.binary .and (.state _) (.alwaysBracket (.data next) observations)))) := form
    | throw "expected the original Memory.Spec hiding, initialization and bracketed next action"
  let spec : Site := ⟨"Memory", [.unit 1, .body]⟩
  unless [mem, ctl, buf] == ([0, 1, 2].map fun i => .declared (spec.child (.binder i))) do
    throw "unexpected hidden coordinates in original Memory.Spec"
  let .bounded _ (.quant .exists) _ (.logic .or (.logic .or
      (.junction .conjunction [_, request, _]) (.junction .conjunction [_, _, _, _, _]))
      (.junction .conjunction [_, _, _, _])) := next.term
    | throw "expected the original INext disjunction of Req, Do and Rsp"
  let .bounded _ (.quant .exists) [(_, .setUnion _ (.recordSet _ read _) (.recordSet _ write _))] _ := request
    | throw "expected Req to use MReq's union as its bound"
  let mreq : Site := ⟨"MemoryInterface", [.unit 2, .body]⟩
  unless [read, write] == [mreq.child (.operand 0), mreq.child (.operand 1)] do
    throw "unexpected record-set origins in Req's bound"
  let observed ← observations.mapM fun e => match e.term with
    | .flexible id => pure id
    | _ => throw "expected a flexible observation in original Memory.Spec"
  unless observed == [memInt, mem, ctl, buf] do
    throw "unexpected observation tuple in original Memory.Spec"
  return form

private def memorySlice (registry : CheckedRegistry) : Except String CheckedForm := do
  let id : BindingId := .declared ⟨"MemoryHost", [.unit 1]⟩
  -- Follow the actual source calls and scope. Select only the first conjunct
  -- of ISpec, before lowering, under the three original Memory.Spec binders.
  let (ctx, root, expr) ← (Temporal.select registry [] signature id).mapError reprStr
  let ctx := { ctx with allowInstances := true }
  let some (scope, spec, .temporalQuant .exists ["mem", "ctl", "buf"] body) ←
      (expandedBody (signature := signature) (fragment := .collections) ctx {} 95 root expr).mapError reprStr
    | throw "expected the original three Memory.Spec binders"
  unless spec == ⟨"Memory", [.unit 1, .body]⟩ do throw s!"unexpected Spec site: {reprStr spec}"
  let (scope, coords) := bindFlexible scope spec ["mem", "ctl", "buf"]
  let some (scope, ispec, .infix _ init (.prefix .always (.action .square _ _))) ←
      (expandedBody ctx scope 94 (spec.child .body) body).mapError reprStr
    | throw "expected the original InternalMemory.ISpec initial and next conjuncts"
  let initSite := ispec.child (.operand 0)
  unless ispec == ⟨"InternalMemory", [.unit 7, .body]⟩ &&
      logicAt ctx ispec == some .and &&
      ctx.target initSite == some (.declared ⟨"InternalMemory", [.unit 1]⟩) do
    throw s!"unexpected ISpec or IInit origin: {reprStr ispec}"
  let init ← (lowerForm ctx scope 93 initSite init).mapError reprStr
  return coords.foldr (Form.flexQuant .exists) init

private def genericGraph : Except String CheckedRegistry := do
  let hidden ← parse "Hidden" r"
---- MODULE Hidden ----
VARIABLES cell, pivot
Out == \EE h : /\ h = cell
               /\ [][h' = pivot]_<<h, cell, pivot>>
RigidOut == \EE h : \E k : [] (cell = k)
UnionOut == \EE h : [][h' = ({cell} \cup ({pivot})')]_<<h, cell, pivot>>
====
"
  let scalar ← parse "Scalar" r"
---- MODULE Scalar ----
CONSTANT c
Read == c
====
"
  let host ← parse "Host" (r"
---- MODULE Host ----
VARIABLE v
I(p) == INSTANCE Hidden WITH cell <- p, pivot <- v
Result == \EE h : I(h)!Out
A == INSTANCE Scalar WITH c <- v'
B == INSTANCE Scalar WITH c <- TRUE
ScalarControl == B!Read /\ [][A!Read]_v
Bare == A!Read
Rigid == I(\E a : a = v)!RigidOut
UnionControl == \EE h : I(h)!UnionOut
====
") [("Hidden", "Hidden"), ("Scalar", "Scalar")]
  resolveGraph [hidden, scalar, host] "Host"

private def checkRejection (body expected : String) : Except String Unit := do
  let hidden ← parse "Hidden" s!"---- MODULE Hidden ----\nOut == {body}\n===="
  let host ← parse "Host" "---- MODULE Host ----\nI == INSTANCE Hidden\nResult == I!Out\n===="
    [("Hidden", "Hidden")]
  let registry ← resolveGraph [hidden, host] "Host"
  let .error error := lowerFormula registry [] signature 96 (.declared ⟨"Host", [.unit 1]⟩)
    | throw s!"expected to reject {body}"
  let home : Site := ⟨"Hidden", [.unit 0, .body]⟩
  match expected, error with
  | "universal", .levels ⟨site, .instanceReplay origin (.unsupported .instanceImplicitBinding)⟩ =>
    unless site == ⟨"Host", [.unit 0]⟩ && origin == home do throw (reprStr error)
  | "action", .levels ⟨site, .failedRequirement requirement⟩ =>
    unless site == home.child .body && requirement.condition == .nonAction (.fixed .action) do
      throw (reprStr error)
  | _, _ => throw (reprStr error)

run_cmd do
  let registry ← ofExcept genericGraph
  let site : Site := ⟨"Host", [.unit 6, .body]⟩
  let .error (.bareAction origin) := lowerFormula registry [] signature 96 (.declared ⟨"Host", [.unit 6]⟩)
    | throwError "bare action promoted to a formula"
  unless site == origin do throwError "wrong bare-action site: {reprStr origin}"
  let .flexQuant .exists _ (.rigidQuant .exists 1 none _) ←
      ofExcept (selected registry (.declared ⟨"Host", [.unit 7]⟩))
    | throwError "the replayed rigid slot must be fresh for the substituted actual"
  ofExcept (checkRejection r"\AA h : h = TRUE" "universal")
  ofExcept (checkRejection r"\EE h : h' = h" "action")

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.Quantifier
deriving instance ToExpr for BinderMap
deriving instance ToExpr for BinderPattern
deriving instance ToExpr for Bounded

-- Quote the production lowering so the kernel checks its behavior equations.
-- Only the constructors used by the admitted source and controls are needed.
private partial def quoteData (flexible : BindingId → Lean.Expr)
    (term : CheckedTerm) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[mkConst ``signature, mkConst ``Fragment.collections] ++ fields)
  let type := node ``DataElab.Term #[]
  let quote := quoteData flexible
  let quoteTerms := fun items => do Meta.mkListLit type (← items.mapM quote)
  let proof ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .flexible id => return node ``Term.flexible #[flexible id]
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .string _ value => return node ``Term.string #[proof, toExpr value]
  | .prime site t => return node ``Term.prime #[toExpr site, ← quote t]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quote l, ← quote r]
  | .mem neg l r => return node ``Term.mem #[toExpr neg, ← quote l, ← quote r]
  | .enum items => return node ``Term.enum #[← quoteTerms items]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quote l, ← quote r]
  | .junction kind items => return node ``Term.junction #[toExpr kind, ← quoteTerms items]
  | .ite condition yes no => return node ``Term.ite #[← quote condition, ← quote yes, ← quote no]
  | .bounded _ kind groups body =>
    let groupType ← Meta.mkAppM ``Prod #[toTypeExpr (List BinderPattern), type]
    let entries ← groups.mapM fun (patterns, domain) => do
      Meta.mkAppM ``Prod.mk #[toExpr patterns, ← quote domain]
    return node ``Term.bounded #[proof, toExpr kind, ← Meta.mkListLit groupType entries, ← quote body]
  | .setUnion _ l r => return node ``Term.setUnion #[proof, ← quote l, ← quote r]
  | .recordSet _ site fields =>
    let fieldType ← Meta.mkAppM ``Prod #[mkConst ``String, type]
    let entries ← fields.mapM fun (name, value) => do
      Meta.mkAppM ``Prod.mk #[toExpr name, ← quote value]
    return node ``Term.recordSet #[proof, toExpr site, ← Meta.mkListLit fieldType entries]
  | .functionSet _ site l r => return node ``Term.functionSet #[proof, toExpr site, ← quote l, ← quote r]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quote bound, ← quote body]
  | .index _ fn key => return node ``Term.index #[proof, ← quote fn, ← quote key]
  | .tuple _ items => return node ``Term.tuple #[proof, ← quoteTerms items]
  | .except _ root clauses =>
    let listType ← Meta.mkAppM ``List #[type]
    let restType ← Meta.mkAppM ``Prod #[listType, type]
    let clauseType ← Meta.mkAppM ``Prod #[mkConst ``Nat, restType]
    let entries ← clauses.mapM fun (slot, keys, body) => do
      let rest ← Meta.mkAppM ``Prod.mk #[← quoteTerms keys, ← quote body]
      Meta.mkAppM ``Prod.mk #[toExpr slot, rest]
    return node ``Term.except #[proof, ← quote root, ← Meta.mkListLit clauseType entries]
  | .external id arity _ args =>
    let key := toExpr id
    let expected ← Meta.mkEq (mkApp (mkConst ``signature) key) (toExpr (some arity))
    let admitted ← Elab.Term.elabTerm (← `(by
      first | exact ite_eq_left (Or.inl rfl) | exact ite_eq_left (Or.inr rfl))) (some expected)
    return node ``Term.external #[key, toExpr arity, admitted, ← quoteTerms args]
  | .choose slot none body =>
    let bound := mkApp (mkConst ``Option.none [0]) (node ``DataElab.Term #[])
    return node ``Term.choose #[toExpr slot, bound, ← quote body]
  | _ => throwError "unexpected replayed data term: {reprStr term}"

private def quoteScoped (flexible : BindingId → Lean.Expr) (e : ScopedExpr signature .collections) :
    Elab.Term.TermElabM Lean.Expr :=
  do Meta.mkAppM ``ScopedExpr.mk #[← quoteData flexible e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePredicate (flexible : BindingId → Lean.Expr) :
    Predicate signature .collections → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped flexible e]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Predicate) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Predicate.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM (quotePredicate flexible))]
  | _ => throwError "unexpected replayed predicate"

private partial def quoteForm (flexible : BindingId → Lean.Expr) :
    CheckedForm → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePredicate flexible p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm flexible p, ← quoteForm flexible q]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Form) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM (quoteForm flexible))]
  | .flexQuant kind id p => do Meta.mkAppM ``Form.flexQuant #[toExpr kind, toExpr id, ← quoteForm flexible p]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm flexible p]
  | .alwaysBracket p obs => do
    let type := mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.alwaysBracket #[← quotePredicate flexible p, ← Meta.mkListLit type (← obs.mapM (quoteScoped flexible))]
  | _ => throwError "unexpected replayed formula"

end

private noncomputable def memoryInit : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  quoteForm Lean.toExpr (← Lean.ofExcept (memorySlice registry))

private noncomputable def memorySpec : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let spec ← Lean.ofExcept (checkedMemorySpec registry)
  Lean.logInfo "Full original Memory.Spec lowered with IInit, INext and all three hidden variables"
  quoteForm Lean.toExpr spec

private noncomputable def writeThroughCacheInit : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← cacheGraph dir
  quoteForm Lean.toExpr (← Lean.ofExcept (checkedCacheInit registry))

private noncomputable def writeThroughCacheReq : ScopedExpr signature .collections := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← cacheGraph dir
  quoteScoped Lean.toExpr (← Lean.ofExcept (checkedCacheReq registry))

-- The host lowering supplies the common body. Parameterize just the three
-- flexible reads so the same denotation proof applies to the source theorem.
private noncomputable def memoryBody (coordinate : Nat → BindingId) : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let .flexQuant .exists _ (.flexQuant .exists _ (.flexQuant .exists _ body)) ←
      Lean.ofExcept (checkedMemorySpec registry)
    | throwError "expected the original Memory.Spec body"
  let coord ← Lean.Elab.Term.elabTerm (Lean.mkIdent `coordinate) none
  quoteForm (fun id => match (List.range 3).find? (fun i => memoryCoordinate i == id) with
    | some i => Lean.mkApp coord (Lean.toExpr i)
    | none => Lean.toExpr id) body

private def splitMemoryBody {sig : ExternalSignature} : Form sig .collections →
    Option (Predicate sig .collections × ScopedExpr sig .collections × Observation sig .collections)
  | .binary .and (.state init) (.alwaysBracket (.data next) observations) =>
    some (init, next, observations)
  | _ => none

private noncomputable abbrev memoryParts (coordinate : Nat → BindingId) :=
  (splitMemoryBody (memoryBody coordinate)).get (by rfl)

private noncomputable abbrev memoryInitPredicate (coordinate : Nat → BindingId) := (memoryParts coordinate).1
private noncomputable abbrev memoryNext (coordinate : Nat → BindingId) := (memoryParts coordinate).2.1
private noncomputable abbrev memoryObservations (coordinate : Nat → BindingId) := (memoryParts coordinate).2.2

private noncomputable def internalMemoryStatement : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let site : Site := ⟨"InternalMemory", [.unit 8]⟩
  let checked ← Lean.ofExcept ((lowerStatement registry [] signature 96 site .collections).mapError reprStr)
  let .binary .implies (.binary .and (.state _) (.alwaysBracket _ _)) (.always (.state _)) := checked.form
    | throwError "expected the original InternalMemory statement ISpec => []TypeInvariant"
  quoteForm Lean.toExpr checked.form

private def invariantConsequent {sig : ExternalSignature} :
    Form sig .collections → Option (Predicate sig .collections)
  | .binary .implies _ (.always (.state inv)) => some inv
  | _ => none

private noncomputable abbrev internalMemoryInvariant :=
  (invariantConsequent internalMemoryStatement).get (by rfl)

private theorem internal_memory_statement_shape :
    internalMemoryStatement =
      .binary .implies (memoryBody internalMemoryCoordinate) (.always (.state internalMemoryInvariant)) :=
  rfl

private noncomputable def scopeControl : CheckedForm := by_elab
  quoteForm Lean.toExpr (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 2]⟩))))

private noncomputable def scalarControl : CheckedForm := by_elab
  quoteForm Lean.toExpr (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 5]⟩))))

private noncomputable def unionControl : CheckedForm := by_elab
  quoteForm Lean.toExpr (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 8]⟩))))

private noncomputable def memoryRequest : CheckedTerm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let id : BindingId := .declared ⟨"MemoryInterface", [.unit 2]⟩
  let expression ← Lean.ofExcept ((Collections.lowerState registry [] signature 96 id).mapError reprStr)
  quoteData Lean.toExpr expression.term

private abbrev V := Value.{0}
private abbrev S := State V
private abbrev MemoryState := ((S × V) × V) × V

private def readMemory : MemoryState → S :=
  extendState (extendState (extendState id (memoryCoordinate 0)) (memoryCoordinate 1)) (memoryCoordinate 2)

private theorem hide_congr.{u, v} {X : Type u} {Y : Type v} {p q : Behavior (X × Y) → Prop} (σ : Behavior X)
    (h : ∀ τ, p τ ↔ q τ) : hide p σ ↔ hide q σ := by
  unfold hide
  exact exists_congr fun τ => and_congr_right fun _ => h τ

private noncomputable def interpretation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) : Interpretation V signature .collections :=
  ⟨policy.collectionOperations invalid, policy.booleans, external⟩

private def scopeStep (s t : (S × V) × V) : Prop := t.2 = s.1.1 visible

private def observeScope (s : (S × V) × V) : List V := [s.2, s.1.2, s.1.1 visible]

private def scopeBody (τ : Behavior ((S × V) × V)) : Prop :=
  (τ 0).2 = (τ 0).1.2 ∧ ∀ n, scopeStep (τ n) (τ (n + 1)) ∨ observeScope (τ (n + 1)) = observeScope (τ n)

private theorem scope_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S) :
    (scopeControl.toFormula (interpretation policy invalid external) ρ).Sat σ ↔ hide (hide scopeBody) σ := by
  change (Formula.existsFlex _).Sat σ ↔ _
  simp only [Form.toFormulaIn]
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro middle
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro τ
  simp [Formula.Sat, Formula.Holds, Form.toFormulaIn, Form.junctionFormulaIn, Form.binaryFormula,
    Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval, Observation.evalIn, Term.eval,
    Action.bracket, Action.unchanged, Action.current, Action.prime, interpretation,
    Booleans.holds_ofProp, scopeBody, scopeStep, observeScope, extendState, visible]

private theorem scalar_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S) :
    (scalarControl.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      ∀ n, (σ (n + 1) visible).isTrue ∨ σ (n + 1) visible = σ n visible := by
  simp [scalarControl, Form.toFormula, Form.toFormulaWith, Form.toFormulaIn, Form.binaryFormula,
    Formula.Sat, Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval,
    Observation.evalIn, Term.eval, Action.bracket, Action.unchanged, Action.current, Action.prime,
    interpretation, Tagged.Policy.booleans, visible]

private theorem union_scope_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S) :
    (unionControl.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      hide (hide fun τ => ∀ n,
        (τ (n + 1)).2 = .set ((SetData.enum [(τ n).1.2]).union
          (SetData.enum [(τ (n + 1)).1.1 visible])) ∨
        observeScope (τ (n + 1)) = observeScope (τ n)) σ := by
  change (Formula.existsFlex _).Sat σ ↔ _
  simp only [Form.toFormulaIn]
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro middle
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro τ
  simp [Formula.Sat, Formula.Holds, Predicate.actionIn, Predicate.evalIn, ScopedExpr.eval,
    Observation.evalIn, Term.eval, Term.evalList, Action.bracket, Action.unchanged, Action.current, Action.prime,
    interpretation, Booleans.holds_ofProp, Operations.collection, Operations.base,
    Tagged.Policy.collectionOperations, Tagged.Policy.operations, observeScope, extendState, visible]

private noncomputable def readRequests (addresses : SetData.{0}) : SetData.{0} :=
  SetData.recordSet [("op", SetData.enum [.string "Rd"]), ("adr", addresses)]

private noncomputable def writeRequests (addresses values : SetData.{0}) : SetData.{0} :=
  SetData.recordSet [("op", SetData.enum [.string "Wr"]), ("adr", addresses), ("val", values)]

private def RequestSchema (addresses values : SetData.{0}) (request : V) : Prop :=
  (readRequests addresses).mem request ∨ (writeRequests addresses values).mem request

private theorem memory_request_mem (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (v : Valuation V) (witnesses : Nat → V)
    (target : State V) (request : V) (addresses values : SetData.{0})
    (adr : v.rigid (interfaceConstant 4) = .set addresses)
    (val : v.rigid (interfaceConstant 5) = .set values) :
    request.mem (memoryRequest.eval (policy.collectionOperations invalid) policy.booleans
      external v witnesses target) ↔
    RequestSchema addresses values request := by
  simp [RequestSchema, readRequests, writeRequests, memoryRequest, Term.eval, Term.evalFields, Term.evalList,
    Operations.collection,
    Tagged.Policy.collectionOperations, Tagged.Policy.operations,
    Value.recordSet, Value.checkRecordSetFields, Value.decodeRecordSetBounds, Except.map, adr, val]

private noncomputable def memoryInitialized (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (s : S) : Prop :=
  let ops := policy.collectionOperations invalid
  let proc := ρ (interfaceConstant 3)
  let val := ρ (interfaceConstant 5)
  let noVal := policy.choice.choose (fun value => ¬Value.mem value val)
  Value.mem (s (coordinate 0)) (ops.functionSet (ρ (interfaceConstant 4)) val) ∧
  s (coordinate 1) = ops.function proc (fun _ => Value.string "rdy") ∧
  s (coordinate 2) = ops.function proc (fun _ => noVal) ∧
  Value.mem (s memInt) (ρ (interfaceConstant 2))

open Classical in
private theorem conjunction_value (B : Booleans V) (values : List V)
    (h : ∀ v ∈ values, B.IsBoolean v) :
    (if B.falseValue ∈ values then B.falseValue
      else if ∀ v ∈ values, B.IsBoolean v then B.trueValue
      else B.invalid (.junction .conjunction) values) = B.ofProp (∀ v ∈ values, B.holds v) := by
  have allHolds : (∀ v ∈ values, B.holds v) ↔ B.falseValue ∉ values := by
    constructor
    · exact fun holds bad => B.not_holds_false (holds _ bad)
    · intro noFalse v hv
      rcases h v hv with rfl | rfl
      · exact B.holds_true
      · exact (noFalse hv).elim
  by_cases bad : B.falseValue ∈ values
  · simp [Booleans.ofProp, allHolds, bad]
  · rw [ite_eq_right bad, ite_eq_left h]
    simp [Booleans.ofProp, allHolds, bad]

private theorem memory_init_state_value (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s : S) :
    (memoryInitPredicate coordinate).eval (interpretation policy invalid external) ρ s s =
      policy.booleans.ofProp (memoryInitialized coordinate policy invalid ρ s) := by
  simp only [memoryInitPredicate, memoryParts, splitMemoryBody, memoryBody, Option.get,
    Predicate.eval, Predicate.evalWith, Predicate.evalIn, Predicate.evalListIn,
    ScopedExpr.eval, Term.eval, interpretation, Bool.false_eq_true, eq_self, ite_false, ite_true]
  erw [conjunction_value]
  · simp [memoryInitialized, Booleans.holds_ofProp, Operations.base,
      Tagged.Policy.collectionOperations, Tagged.Policy.operations, Operations.collection,
      memInt, withWitness]
  · simp [Booleans.isBoolean_ofProp, Operations.base, Tagged.Policy.collectionOperations,
      Tagged.Policy.operations]

private theorem memory_init_state_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s : S) :
    (memoryInitPredicate coordinate).toAction (interpretation policy invalid external) ρ s s ↔
      memoryInitialized coordinate policy invalid ρ s := by
  change policy.booleans.holds ((memoryInitPredicate coordinate).eval _ ρ s s) ↔ _
  rw [memory_init_state_value, Booleans.holds_ofProp]

private noncomputable def cacheFunction (path : Path) (slot : Nat) (domain : BindingId)
    (body : CheckedTerm) : CheckedTerm :=
  .function rfl ⟨cacheInitSite.moduleId, path⟩
    (.declared ⟨cacheInitSite.moduleId, path ++ [.bound 0, .binder 0]⟩) slot (.rigid domain) body

private noncomputable def cacheValueTerm : CheckedTerm :=
  let path := [.unit 4, .body, .operand 1, .operand 1]
  cacheFunction path 0 (interfaceConstant 3) <|
    cacheFunction (path ++ [.body]) 1 (interfaceConstant 4) <|
      .choose 2 none (.mem true (.witness 2) (.rigid (interfaceConstant 5)))

private theorem write_through_cache_init_shape :
    writeThroughCacheInit = .state (.junction .conjunction [
      memoryInitPredicate cacheCoordinate,
      .data ⟨.eq false (.flexible (cacheCoordinate 3)) cacheValueTerm, [], rfl⟩,
      .data ⟨.eq false (.flexible (cacheCoordinate 4)) (.tuple rfl []), [], rfl⟩]) :=
  rfl

private theorem write_through_cache_init_denotation (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (σ : Behavior S) :
    (writeThroughCacheInit.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      let s := σ 0
      let ops := policy.collectionOperations invalid
      let noVal := policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))
      memoryInitialized cacheCoordinate policy invalid ρ s ∧
      s (cacheCoordinate 3) = ops.function (ρ (interfaceConstant 3))
        (fun _ => ops.function (ρ (interfaceConstant 4)) (fun _ => noVal)) ∧
      s (cacheCoordinate 4) = Value.tuple [] := by
  rw [write_through_cache_init_shape]
  change (Predicate.junction .conjunction _).toStatePred (interpretation policy invalid external) ρ (σ 0) ↔ _
  simp only [Predicate.toStatePred, Predicate.toAction, Predicate.actionWith, Predicate.actionIn,
    Predicate.evalIn, Predicate.evalListIn, ScopedExpr.eval, cacheValueTerm, cacheFunction,
    Term.eval, Term.evalList, interpretation, Bool.false_eq_true, ↓reduceIte]
  erw [conjunction_value]
  · simp [Booleans.holds_ofProp, Operations.base, Operations.collection,
      Tagged.Policy.collectionOperations, Tagged.Policy.operations, withWitness]
    exact fun _ _ => memory_init_state_denotation cacheCoordinate policy invalid external ρ (σ 0)
  · simp [Booleans.isBoolean_ofProp, Operations.base, Operations.collection,
      Tagged.Policy.collectionOperations, Tagged.Policy.operations]
    change policy.booleans.IsBoolean ((memoryInitPredicate cacheCoordinate).eval
      (interpretation policy invalid external) ρ (σ 0) (σ 0))
    rw [memory_init_state_value]
    exact Booleans.isBoolean_ofProp _ _

private theorem memory_init_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S) :
    (memoryInit.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      hide (hide (hide (fun τ => memoryInitialized memoryCoordinate policy invalid ρ (readMemory (τ 0))))) σ := by
  change (Formula.existsFlex _).Sat σ ↔ _
  simp only [Form.toFormulaIn]
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro mem
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro ctl
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro τ
  exact memory_init_state_denotation memoryCoordinate policy invalid external ρ (readMemory (τ 0))

private structure MemoryBranches (sig : ExternalSignature) where
  processorSlot : Nat
  req : Term sig .collections
  doStep : Term sig .collections
  rsp : Term sig .collections

private def splitMemoryNext {sig : ExternalSignature} : Term sig .collections → Option (MemoryBranches sig)
  | .bounded _ (.quant .exists) [([.name slot], _)] (.logic .or (.logic .or req step) rsp) =>
    some ⟨slot, req, step, rsp⟩
  | _ => none

private noncomputable def memoryBranches (coordinate : Nat → BindingId) : MemoryBranches signature :=
  (splitMemoryNext (memoryNext coordinate).term).get (by rfl)

private noncomputable def interfaceCall (external : ExternalInterpretation V signature) (i : Nat)
    (admitted : signature (interfaceConstant i) = some 4) (p data current next : V) : V :=
  (external (interfaceConstant i) 4 admitted).apply [p, data, current, next]

private noncomputable abbrev send (external : ExternalInterpretation V signature) :=
  interfaceCall external 0 (ite_eq_left (Or.inl rfl))
private noncomputable abbrev reply (external : ExternalInterpretation V signature) :=
  interfaceCall external 1 (ite_eq_left (Or.inr rfl))

private def BooleanInterface (policy : Tagged.Policy) (call : V → V → V → V → V) : Prop :=
  ∀ p data current next, policy.booleans.IsBoolean (call p data current next)

private noncomputable def reqStep (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature)
    (addresses values : SetData.{0}) (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let update := Value.update policy.numeric
  let mem := coordinate 0
  let ctl := coordinate 1
  let buf := coordinate 2
  apply (s ctl) p = .string "rdy" ∧
    (∃ request, RequestSchema addresses values request ∧
      (send external p request (s memInt) (t memInt)).isTrue ∧
      t buf = update (s buf) p request ∧
      t ctl = update (s ctl) p (.string "busy")) ∧
    t mem = s mem

open Classical in
private noncomputable def doStep (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (ρ : RigidEnv V) (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let update := Value.update policy.numeric
  let mem := coordinate 0
  let ctl := coordinate 1
  let buf := coordinate 2
  let request := apply (s buf) p
  let address := apply request (.string "adr")
  let write := apply request (.string "op") = .string "Wr"
  let noVal := policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))
  apply (s ctl) p = .string "busy" ∧
    t mem = (if write then update (s mem) address (apply request (.string "val")) else s mem) ∧
    t buf = update (s buf) p (if write then noVal else apply (s mem) address) ∧
    t ctl = update (s ctl) p (.string "done") ∧
    t memInt = s memInt

private noncomputable def rspStep (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature)
    (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let mem := coordinate 0
  let ctl := coordinate 1
  let buf := coordinate 2
  apply (s ctl) p = .string "done" ∧
    (reply external p (apply (s buf) p) (s memInt) (t memInt)).isTrue ∧
    t ctl = Value.update policy.numeric (s ctl) p (.string "rdy") ∧
    Value.tuple [t mem, t buf] = Value.tuple [s mem, s buf]

private noncomputable def memoryINext (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (processes addresses values : SetData.{0}) (s t : S) : Prop :=
  ∃ p, processes.mem p ∧
    (reqStep coordinate policy external addresses values s t p ∨
      doStep coordinate policy ρ s t p ∨ rspStep coordinate policy external s t p)

private noncomputable def observeMemory (coordinate : Nat → BindingId) (s : S) : List V :=
  [s memInt, s (coordinate 0), s (coordinate 1), s (coordinate 2)]

private theorem or_ofProp (B : Booleans V) (p q : Prop) :
    Logic.or.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (p ∨ q) := by
  classical
  have distinct : B.falseValue ≠ B.trueValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq, distinct, B.not_holds_false]

private theorem and_ofProp (B : Booleans V) (p q : Prop) :
    Logic.and.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (p ∧ q) := by
  classical
  have distinct : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq, distinct, B.holds_true]

private theorem quantify_name (ops : CollectionOperations V) (p : (Nat → V) → Prop)
    (slot : Nat) (domain : V) (witnesses : Nat → V) :
    Bounded.quantify ops .exists p (Bounded.axes [([.name slot], domain)]) witnesses ↔
      ∃ x, ops.mem x domain ∧ p (withWitness witnesses slot x) := by
  simp [Bounded.axes, Bounded.quantify, BinderPattern.bind]

private theorem eval_conjunction (ops : CollectionOperations V) (B : Booleans V)
    (external : ExternalInterpretation V signature) (v : Valuation V) (w : Nat → V) (t : S)
    (items : List CheckedTerm)
    (h : ∀ value ∈ Term.evalList ops B external v items w t, B.IsBoolean value) :
    Term.eval ops B external v (.junction .conjunction items) w t =
      B.ofProp (∀ value ∈ Term.evalList ops B external v items w t, B.holds value) :=
  conjunction_value B _ h

private theorem eval_exists_name (ops : CollectionOperations V) (B : Booleans V)
    (external : ExternalInterpretation V signature) (v : Valuation V) (w : Nat → V) (t : S)
    (slot : Nat) (bound body : CheckedTerm) :
    Term.eval ops B external v (.bounded rfl (.quant .exists) [([.name slot], bound)] body) w t =
      B.ofProp (∃ x, ops.mem x (bound.eval ops B external v w t) ∧
        B.holds (body.eval ops B external v (withWitness w slot x) t)) := by
  simp only [Term.eval, Term.evalBounds, Operations.collection, cast_eq, quantify_name]

private noncomputable def evalMemory (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (term : CheckedTerm) : V :=
  term.eval (policy.collectionOperations invalid) policy.booleans external ⟨ρ, s⟩ witnesses t

private theorem memory_do_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) :
    evalMemory policy invalid external ρ s t (withWitness witnesses (memoryBranches coordinate).processorSlot p)
      (memoryBranches coordinate).doStep = policy.booleans.ofProp (doStep coordinate policy ρ s t p) := by
  classical
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, memoryParts, splitMemoryBody,
    memoryBody, Option.get,
    Term.eval, Term.evalList, Term.evalClauses, withWitness,
    Bool.false_eq_true, ite_false, ite_true]
  erw [conjunction_value]
  · simp [doStep, Booleans.holds_ofProp, Operations.base, Operations.collection,
      Tagged.Policy.collectionOperations, Tagged.Policy.operations,
      Value.updateClauses, Value.updatePath, Booleans.isBoolean_ofProp]
  · simp [Booleans.isBoolean_ofProp]

private theorem memory_rsp_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) (replyBoolean : BooleanInterface policy (reply external)) :
    evalMemory policy invalid external ρ s t (withWitness witnesses (memoryBranches coordinate).processorSlot p)
      (memoryBranches coordinate).rsp = policy.booleans.ofProp (rspStep coordinate policy external s t p) := by
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, memoryParts, splitMemoryBody,
    memoryBody, Option.get,
    Term.eval, Term.evalList, Term.evalClauses, withWitness,
    Bool.false_eq_true, ite_false, ite_true]
  erw [conjunction_value]
  · simp [rspStep, Booleans.holds_ofProp, Operations.collection, Tagged.Policy.collectionOperations,
      Value.updateClauses, Value.updatePath]
    rfl
  · simp [Booleans.isBoolean_ofProp]
    exact replyBoolean _ _ _ _

private theorem memory_req_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) (addresses values : SetData.{0})
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external)) :
    evalMemory policy invalid external ρ s t (withWitness witnesses (memoryBranches coordinate).processorSlot p)
      (memoryBranches coordinate).req = policy.booleans.ofProp (reqStep coordinate policy external addresses values s t p) := by
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, memoryParts, splitMemoryBody,
    memoryBody, Option.get]
  rw [eval_conjunction]
  · simp only [Term.evalList, eval_exists_name, List.forall_mem_cons, List.not_mem_nil,
      false_implies, Booleans.holds_ofProp]
    unfold reqStep
    congr 1
    apply propext
    refine and_congr ?_ (and_congr (exists_congr fun request => and_congr ?_ ?_) ?_)
    · simp [Term.eval, withWitness, Booleans.holds_ofProp, Operations.collection,
        Tagged.Policy.collectionOperations]
    · exact memory_request_mem policy invalid external ⟨ρ, s⟩ _ t request addresses values adr val
    · rw [eval_conjunction]
      · simp [Term.evalList, Term.eval, Term.evalClauses, withWitness, Booleans.holds_ofProp,
          Operations.collection, Tagged.Policy.collectionOperations, Value.updateClauses,
          Value.updatePath]
        exact fun _ _ => Iff.rfl
      · simp [Term.evalList, Term.eval, withWitness, Booleans.isBoolean_ofProp]
        exact sendBoolean _ _ _ _
    · simp [Term.eval, Booleans.holds_ofProp]
  · simp [Term.evalList, Term.eval, Booleans.isBoolean_ofProp]

private noncomputable def cacheObservation : CheckedTerm :=
  .tuple rfl [.flexible (cacheCoordinate 3), .flexible (cacheCoordinate 4)]

private theorem write_through_cache_req_shape :
    writeThroughCacheReq.term = .logic .and (memoryBranches cacheCoordinate).req
      (.eq false (.prime ⟨"WriteThroughCache", [.unit 7, .body, .operand 1]⟩ cacheObservation)
        cacheObservation) ∧
    writeThroughCacheReq.slots = [(memoryBranches cacheCoordinate).processorSlot] :=
  ⟨rfl, rfl⟩

private theorem write_through_cache_req_denotation
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) (addresses values : SetData.{0})
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external)) :
    policy.booleans.holds (writeThroughCacheReq.eval (interpretation policy invalid external) ρ
      (withWitness witnesses (memoryBranches cacheCoordinate).processorSlot p) s t) ↔
      reqStep cacheCoordinate policy external addresses values s t p ∧
      Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
        Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)] := by
  change policy.booleans.holds (evalMemory policy invalid external ρ s t
    (withWitness witnesses (memoryBranches cacheCoordinate).processorSlot p) writeThroughCacheReq.term) ↔ _
  rw [write_through_cache_req_shape.1]
  change policy.booleans.holds (Logic.and.eval policy.booleans
    (evalMemory policy invalid external ρ s t
      (withWitness witnesses (memoryBranches cacheCoordinate).processorSlot p)
      (memoryBranches cacheCoordinate).req)
    (policy.booleans.ofProp (_ = _))) ↔ _
  rw [memory_req_denotation cacheCoordinate policy invalid external ρ s t witnesses p addresses values adr val
    sendBoolean, and_ofProp, Booleans.holds_ofProp]
  rfl

private theorem memory_next_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (Predicate.data (memoryNext coordinate)).toAction (interpretation policy invalid external) ρ s t ↔
      memoryINext coordinate policy external ρ processes addresses values s t := by
  unfold memoryINext
  let witnesses : Nat → V := fun _ => .set (SetData.enum [])
  change policy.booleans.holds (evalMemory policy invalid external ρ s t witnesses (memoryNext coordinate).term) ↔ _
  let branches := memoryBranches coordinate
  have shape : (memoryNext coordinate).term = .bounded rfl (.quant .exists)
      [([.name branches.processorSlot], .rigid (interfaceConstant 3))]
      (.logic .or (.logic .or branches.req branches.doStep) branches.rsp) := rfl
  rw [shape]
  unfold evalMemory
  rw [eval_exists_name, Booleans.holds_ofProp]
  simp only [Term.eval, Tagged.Policy.collectionOperations, Tagged.Policy.operations, proc, Value.mem_set]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  let w := withWitness witnesses branches.processorSlot p
  let eval := evalMemory policy invalid external ρ s t w
  change policy.booleans.holds (Logic.or.eval policy.booleans
    (Logic.or.eval policy.booleans (eval branches.req) (eval branches.doStep)) (eval branches.rsp)) ↔ _
  simp only [eval, w, branches,
    memory_req_denotation coordinate policy invalid external ρ s t witnesses p addresses values adr val sendBoolean,
    memory_do_denotation, memory_rsp_denotation coordinate policy invalid external ρ s t witnesses p replyBoolean,
    or_ofProp, Booleans.holds_ofProp, or_assoc]

private theorem memory_bracket_denotation (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    ((Predicate.data (memoryNext coordinate)).toAction (interpretation policy invalid external) ρ).bracket
        ((memoryObservations coordinate).eval (interpretation policy invalid external) ρ) s t ↔
      memoryINext coordinate policy external ρ processes addresses values s t ∨ observeMemory coordinate t = observeMemory coordinate s := by
  change ((Predicate.data (memoryNext coordinate)).toAction (interpretation policy invalid external) ρ s t ∨
    observeMemory coordinate t = observeMemory coordinate s) ↔ _
  rw [memory_next_denotation coordinate policy invalid external ρ s t processes addresses values proc adr val
    sendBoolean replyBoolean]

private noncomputable def memoryBehavior (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (processes addresses values : SetData.{0}) (τ : Behavior MemoryState) : Prop :=
  memoryInitialized memoryCoordinate policy invalid ρ (readMemory (τ 0)) ∧ ∀ n,
    memoryINext memoryCoordinate policy external ρ processes addresses values (readMemory (τ n)) (readMemory (τ (n + 1))) ∨
      observeMemory memoryCoordinate (readMemory (τ (n + 1))) = observeMemory memoryCoordinate (readMemory (τ n))

private theorem memory_spec_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (memorySpec.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      hide (hide (hide (memoryBehavior policy invalid external ρ processes addresses values))) σ := by
  change (Formula.existsFlex (.existsFlex (.existsFlex _))).Sat σ ↔ _
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro mem
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro ctl
  rw [Formula.sat_existsFlex]
  apply hide_congr
  intro τ
  let I := interpretation policy invalid external
  change ((memoryInitPredicate memoryCoordinate).toAction I ρ (readMemory (τ 0)) (readMemory (τ 0)) ∧ ∀ n, 0 ≤ n →
    ((Predicate.data (memoryNext memoryCoordinate)).toAction I ρ).bracket ((memoryObservations memoryCoordinate).eval I ρ)
      (readMemory (τ n)) (readMemory (τ (n + 1)))) ↔ _
  simp only [memoryBehavior, Nat.zero_le, true_implies]
  exact and_congr (memory_init_state_denotation memoryCoordinate policy invalid external ρ _)
    (forall_congr' fun n => memory_bracket_denotation memoryCoordinate policy invalid external ρ
      (readMemory (τ n)) (readMemory (τ (n + 1))) processes addresses values proc adr val sendBoolean replyBoolean)

private theorem hide_memory_iff (p : Behavior MemoryState → Prop) (σ : Behavior S) :
    hide (hide (hide p)) σ ↔ ∃ τ, StutterEquiv σ (τ.map fun s => s.1.1.1) ∧ p τ := by
  constructor
  · rintro ⟨mem, hmem, ctl, hctl, τ, hbuf, hτ⟩
    exact ⟨τ, hmem.trans ((hctl.map Prod.fst).trans (hbuf.map fun s : (S × V) × V => s.1.1)), hτ⟩
  · rintro ⟨τ, hσ, hτ⟩
    let mem : Behavior (S × V) := τ.map fun s => s.1.1
    exact ⟨mem, hσ, τ.map Prod.fst, StutterEquiv.refl _, τ, StutterEquiv.refl _, hτ⟩

private theorem memory_spec_trace_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (memorySpec.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      ∃ τ : Behavior MemoryState, StutterEquiv σ (τ.map fun s => s.1.1.1) ∧
        memoryBehavior policy invalid external ρ processes addresses values τ :=
  (memory_spec_denotation policy invalid external ρ σ processes addresses values proc adr val
    sendBoolean replyBoolean).trans (hide_memory_iff _ σ)

private theorem memory_behavior_stutter (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (processes addresses values : SetData.{0}) :
    StutterInvariant (memoryBehavior policy invalid external ρ processes addresses values) := by
  let body : Formula MemoryState := .conj
    (.state fun s => memoryInitialized memoryCoordinate policy invalid ρ (readMemory s))
    (.alwaysBracket (fun s t => memoryINext memoryCoordinate policy external ρ processes addresses values (readMemory s) (readMemory t))
      (observeMemory memoryCoordinate ∘ readMemory))
  intro τ υ h
  simpa only [body, Formula.Sat, Formula.Holds, Nat.zero_le, true_implies, Action.bracket, Action.unchanged,
    Action.prime, Action.current, Function.comp_apply, memoryBehavior] using body.sat_stutterInvariant h

private theorem memory_behavior_congr (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (processes addresses values : SetData.{0})
    (τ υ : Behavior MemoryState) (h : ∀ n, observeMemory memoryCoordinate (readMemory (τ n)) = observeMemory memoryCoordinate (readMemory (υ n))) :
    memoryBehavior policy invalid external ρ processes addresses values τ ↔
      memoryBehavior policy invalid external ρ processes addresses values υ := by
  have coordinates (n : Nat) :
      readMemory (τ n) memInt = readMemory (υ n) memInt ∧
      readMemory (τ n) (memoryCoordinate 0) = readMemory (υ n) (memoryCoordinate 0) ∧
      readMemory (τ n) (memoryCoordinate 1) = readMemory (υ n) (memoryCoordinate 1) ∧
      readMemory (τ n) (memoryCoordinate 2) = readMemory (υ n) (memoryCoordinate 2) := by
    simpa only [observeMemory, List.cons.injEq, and_true] using h n
  obtain ⟨hInt, hMem, hCtl, hBuf⟩ := coordinates 0
  refine and_congr (by simp only [memoryInitialized, hInt, hMem, hCtl, hBuf]) (forall_congr' fun n => ?_)
  obtain ⟨hInt, hMem, hCtl, hBuf⟩ := coordinates n
  obtain ⟨hInt', hMem', hCtl', hBuf'⟩ := coordinates (n + 1)
  simp only [memoryINext, reqStep, doStep, rspStep]
  rw [hBuf]
  simp only [hInt, hMem, hCtl, hInt', hMem', hCtl', hBuf', h]

private theorem memory_spec_visible_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (memorySpec.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      ∃ τ : Behavior MemoryState, StutterEquiv (σ.map (· memInt)) (τ.map fun s => s.1.1.1 memInt) ∧
        memoryBehavior policy invalid external ρ processes addresses values τ := by
  rw [memory_spec_trace_denotation policy invalid external ρ σ processes addresses values proc adr val
    sendBoolean replyBoolean]
  constructor
  · rintro ⟨τ, hσ, hτ⟩
    exact ⟨τ, hσ.map (· memInt), hτ⟩
  · rintro ⟨τ, ⟨r, t, agrees⟩, hτ⟩
    let lifted : Behavior MemoryState := fun n =>
      let s := τ.retime t n
      (((σ.retime r n, s.1.1.2), s.1.2), s.2)
    refine ⟨lifted, StutterEquiv.retime σ r, ?_⟩
    apply (memory_behavior_congr policy invalid external ρ processes addresses values (τ.retime t) lifted ?_).mp
    · exact (memory_behavior_stutter policy invalid external ρ processes addresses values
        (StutterEquiv.retime τ t)).mp hτ
    · intro n
      have hn : (σ.retime r n) memInt = (τ.retime t n).1.1.1 memInt := congrFun agrees n
      simp [observeMemory, lifted, readMemory, extendState, memoryCoordinate, memInt, hn]

private noncomputable def controllerStates : SetData.{0} :=
  SetData.enum [.string "rdy", .string "busy", .string "done"]

private noncomputable def bufferRange (policy : Tagged.Policy) (ρ : RigidEnv V)
    (addresses values : SetData.{0}) : SetData.{0} :=
  (((readRequests addresses).union (writeRequests addresses values)).union values).union
    (SetData.enum [policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))])

private def memoryTypeInvariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    (processes addresses values : SetData.{0}) (mem ctl buf : V) : Prop :=
  (addresses.functionSet values).mem mem ∧
  (processes.functionSet controllerStates).mem ctl ∧
  (processes.functionSet (bufferRange policy ρ addresses values)).mem buf

private theorem memory_type_invariant_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s : S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values) :
    internalMemoryInvariant.toStatePred (interpretation policy invalid external) ρ s ↔
      memoryTypeInvariant policy ρ processes addresses values
        (s (internalMemoryCoordinate 0)) (s (internalMemoryCoordinate 1)) (s (internalMemoryCoordinate 2)) := by
  simp only [internalMemoryInvariant, invariantConsequent, internalMemoryStatement, Option.get,
    Predicate.toStatePred, Predicate.toAction, Predicate.actionWith,
    Predicate.actionIn, Predicate.evalIn, Predicate.evalListIn, ScopedExpr.eval, Term.eval, Term.evalList,
    Term.evalFields, interpretation, Bool.false_eq_true, eq_self, ite_false, ite_true]
  erw [conjunction_value]
  · simp [memoryTypeInvariant, controllerStates, bufferRange, readRequests, writeRequests, internalMemoryCoordinate,
      Booleans.holds_ofProp, Operations.base, Operations.collection, Tagged.Policy.collectionOperations,
      Tagged.Policy.operations, Value.recordSet, Value.checkRecordSetFields, Value.decodeRecordSetBounds,
      Except.map, withWitness, proc, adr, val]
  · simp [Booleans.isBoolean_ofProp]

private theorem constant_in_function_set (domain range : SetData.{0}) (value : V) (h : range.mem value) :
    (domain.functionSet range).mem (.function (Graph.ofFn domain fun _ => value)) := by
  refine SetData.mem_functionSet.mpr ⟨_, rfl, Graph.domain_ofFn _ _, fun x y hxy => ?_⟩
  exact (Graph.relates_ofFn.mp hxy).2 ▸ h

private theorem memory_init_type_invariant (coordinate : Nat → BindingId)
    (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (s : S) (processes addresses values : SetData.{0})
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (init : memoryInitialized coordinate policy invalid ρ s) :
    memoryTypeInvariant policy ρ processes addresses values
      (s (coordinate 0)) (s (coordinate 1)) (s (coordinate 2)) := by
  obtain ⟨hMem, hCtl, hBuf, _⟩ := init
  refine ⟨?_, ?_, ?_⟩
  · simpa [Tagged.Policy.collectionOperations, adr, val] using hMem
  · rw [hCtl]
    simp only [Tagged.Policy.collectionOperations, proc, Value.asSet_set]
    exact constant_in_function_set _ _ _ (by simp [controllerStates, SetData.mem_enum])
  · rw [hBuf]
    simp only [Tagged.Policy.collectionOperations, proc, Value.asSet_set]
    exact constant_in_function_set _ _ _ (by simp [bufferRange, SetData.mem_union, SetData.mem_enum])

private theorem update_in_function_set (policy : Unspecified.{0}) (domain range : SetData.{0}) (f key value : V)
    (functionTyped : (domain.functionSet range).mem f) (valueTyped : range.mem value) :
    (domain.functionSet range).mem (Value.update policy f key value) := by
  obtain ⟨g, rfl, hDomain, hRange⟩ := SetData.mem_functionSet.mp functionTyped
  by_cases hKey : g.domain.mem key
  · rw [Value.update_function]
    refine SetData.mem_functionSet.mpr ⟨_, rfl, (Graph.domain_update _ _ _).trans hDomain, ?_⟩
    intro x y updated
    have lookup := Graph.lookup_eq_some.mpr updated
    by_cases same : x = key
    · subst x
      rw [Graph.lookup_update hKey] at lookup
      exact (Option.some.inj lookup) ▸ valueTyped
    · rw [Graph.lookup_update_other same] at lookup
      exact hRange _ _ (Graph.lookup_eq_some.mp lookup)
  · rw [Value.update_missing policy hKey]
    exact functionTyped

private theorem apply_of_typed_function (policy : Unspecified.{0}) {domain range : SetData.{0}}
    {f x : V} (typed : (domain.functionSet range).mem f) (hx : domain.mem x) :
    range.mem (Value.apply policy f x) := by
  obtain ⟨g, rfl, hd, hr⟩ := SetData.mem_functionSet.mp typed
  obtain ⟨y, hy⟩ := Graph.mem_domain.mp (hd.symm ▸ hx)
  rw [Value.apply_function policy hy]
  exact hr x y hy

open Classical in
private theorem apply_update_of_typed_function (policy : Unspecified.{0}) {domain range : SetData.{0}}
    {f key x value : V} (typed : (domain.functionSet range).mem f) (hKey : domain.mem key) (hx : domain.mem x) :
    Value.apply policy (Value.update policy f key value) x =
      (if x = key then value else Value.apply policy f x) := by
  classical
  obtain ⟨g, rfl, hd, _⟩ := SetData.mem_functionSet.mp typed
  rw [Value.update_function]
  by_cases same : x = key
  · subst x
    rw [ite_eq_left rfl, Value.apply_function policy (Graph.lookup_eq_some.mp (Graph.lookup_update (hd.symm ▸ hKey)))]
  · obtain ⟨y, hy⟩ := Graph.mem_domain.mp (hd.symm ▸ hx)
    have updated : (g.update key value).relates x y := Graph.lookup_eq_some.mp
      ((Graph.lookup_update_other same).trans (Graph.lookup_eq_some.mpr hy))
    rw [ite_eq_right same, Value.apply_function policy hy, Value.apply_function policy updated]

private theorem apply_record_field (policy : Unspecified.{0})
    {fields : List (String × SetData.{0})} {record : V} {name : String} {bound : SetData.{0}}
    (typed : (SetData.recordSet fields).mem record) (field : (name, bound) ∈ fields) :
    bound.mem (Value.apply policy record (.string name)) := by
  obtain ⟨g, rfl, _, fits⟩ := SetData.mem_recordSet.mp typed
  obtain ⟨value, lookup, mem⟩ := fits name bound field
  rwa [Value.apply_function policy (Graph.lookup_eq_some.mp lookup)]

private theorem request_schema_fields (policy : Unspecified.{0}) {addresses values : SetData.{0}}
    {request : V} (schema : RequestSchema addresses values request) :
    let apply := Value.apply policy request
    (apply (.string "op") = .string "Rd" ∧ addresses.mem (apply (.string "adr"))) ∨
      (apply (.string "op") = .string "Wr" ∧ addresses.mem (apply (.string "adr")) ∧
        values.mem (apply (.string "val"))) := by
  rcases schema with read | write
  · refine Or.inl ⟨?_, apply_record_field policy read (by simp)⟩
    simpa [SetData.mem_enum] using
      (apply_record_field policy read (name := "op") (bound := SetData.enum [.string "Rd"])
        (by simp))
  · refine Or.inr ⟨?_, apply_record_field policy write (by simp),
      apply_record_field policy write (by simp)⟩
    simpa [SetData.mem_enum] using
      (apply_record_field policy write (name := "op") (bound := SetData.enum [.string "Wr"])
        (by simp))

private def BusyRequests (policy : Tagged.Policy) (processes addresses values : SetData.{0})
    (ctl buf : V) : Prop :=
  ∀ p, processes.mem p → Value.apply policy.numeric ctl p = .string "busy" →
    RequestSchema addresses values (Value.apply policy.numeric buf p)

private def memoryStrengthenedInvariant (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (ρ : RigidEnv V) (processes addresses values : SetData.{0}) (s : S) : Prop :=
  memoryTypeInvariant policy ρ processes addresses values (s (coordinate 0)) (s (coordinate 1)) (s (coordinate 2)) ∧
    BusyRequests policy processes addresses values (s (coordinate 1)) (s (coordinate 2))

private theorem memory_init_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (ρ : RigidEnv V) (s : S) (processes addresses values : SetData.{0})
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (init : memoryInitialized coordinate policy invalid ρ s) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values s := by
  refine ⟨memory_init_type_invariant coordinate policy invalid ρ s processes addresses values proc adr val init, ?_⟩
  intro p hp busy
  have ctl : s (coordinate 1) = .function (Graph.ofFn processes fun _ => .string "rdy") := by
    simpa [Tagged.Policy.collectionOperations, proc] using init.2.1
  rw [ctl, Value.apply_function policy.numeric (Graph.relates_ofFn.mpr ⟨hp, rfl⟩)] at busy
  simp [Value.string_injective.eq_iff] at busy

private theorem memory_stutter_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (ρ : RigidEnv V) (s t : S) (processes addresses values : SetData.{0})
    (unchanged : observeMemory coordinate t = observeMemory coordinate s)
    (strong : memoryStrengthenedInvariant coordinate policy ρ processes addresses values s) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values t := by
  simp only [observeMemory, List.cons.injEq, and_true] at unchanged
  simpa only [memoryStrengthenedInvariant, unchanged.2.1, unchanged.2.2.1, unchanged.2.2.2] using strong

private theorem busy_requests_after_update (policy : Tagged.Policy)
    {processes addresses values bufferValues : SetData.{0}} {ctl buf p status entry : V}
    (ctlTyped : (processes.functionSet controllerStates).mem ctl)
    (bufTyped : (processes.functionSet bufferValues).mem buf) (hp : processes.mem p)
    (previous : BusyRequests policy processes addresses values ctl buf)
    (selected : status = .string "busy" → RequestSchema addresses values entry) :
    BusyRequests policy processes addresses values
      (Value.update policy.numeric ctl p status) (Value.update policy.numeric buf p entry) := by
  intro q hq busy
  rw [apply_update_of_typed_function policy.numeric ctlTyped hp hq] at busy
  rw [apply_update_of_typed_function policy.numeric bufTyped hp hq]
  by_cases same : q = p
  · rw [ite_eq_left same] at busy ⊢
    exact selected busy
  · rw [ite_eq_right same] at busy ⊢
    exact previous q hq busy

private theorem memory_req_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0}) (p : V) (hp : processes.mem p)
    (strong : memoryStrengthenedInvariant coordinate policy ρ processes addresses values s)
    (step : reqStep coordinate policy external addresses values s t p) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values t := by
  obtain ⟨_, ⟨request, hReq, _, hBuf, hCtl⟩, hMem⟩ := step
  obtain ⟨⟨memTyped, ctlTyped, bufTyped⟩, busy⟩ := strong
  have requestTyped : (bufferRange policy ρ addresses values).mem request := by
    simp only [bufferRange, SetData.mem_union]
    exact Or.inl (Or.inl hReq)
  unfold memoryStrengthenedInvariant memoryTypeInvariant
  rw [hMem, hCtl, hBuf]
  exact ⟨⟨memTyped, update_in_function_set _ _ _ _ _ _ ctlTyped (by simp [controllerStates, SetData.mem_enum]),
      update_in_function_set _ _ _ _ _ _ bufTyped requestTyped⟩,
    busy_requests_after_update policy ctlTyped bufTyped hp busy (fun _ => hReq)⟩

private theorem memory_do_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (ρ : RigidEnv V) (s t : S) (processes addresses values : SetData.{0}) (p : V) (hp : processes.mem p)
    (strong : memoryStrengthenedInvariant coordinate policy ρ processes addresses values s)
    (step : doStep coordinate policy ρ s t p) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values t := by
  classical
  obtain ⟨⟨memTyped, ctlTyped, bufTyped⟩, busy⟩ := strong
  obtain ⟨guard, hMem, hBuf, hCtl, _⟩ := step
  let request := Value.apply policy.numeric (s (coordinate 2)) p
  let address := Value.apply policy.numeric request (.string "adr")
  let write := Value.apply policy.numeric request (.string "op") = .string "Wr"
  let response := if write then policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))
    else Value.apply policy.numeric (s (coordinate 0)) address
  change t (coordinate 0) = (if write then Value.update policy.numeric (s (coordinate 0)) address
    (Value.apply policy.numeric request (.string "val")) else s (coordinate 0)) at hMem
  change t (coordinate 2) = Value.update policy.numeric (s (coordinate 2)) p response at hBuf
  have types : (addresses.functionSet values).mem (t (coordinate 0)) ∧
      (bufferRange policy ρ addresses values).mem response := by
    rcases request_schema_fields policy.numeric (busy p hp guard) with ⟨hRead, hAdr⟩ | ⟨hWrite, _, hVal⟩
    · have notWrite : ¬write := by
        simp [write, request, hRead, Value.string_injective.eq_iff]
      refine ⟨?_, ?_⟩
      · rw [hMem, ite_eq_right notWrite]
        exact memTyped
      · simp only [response, ite_eq_right notWrite, bufferRange, SetData.mem_union]
        exact Or.inl (Or.inr (apply_of_typed_function policy.numeric memTyped hAdr))
    · have isWrite : write := hWrite
      refine ⟨?_, ?_⟩
      · rw [hMem, ite_eq_left isWrite]
        exact update_in_function_set _ _ _ _ _ _ memTyped hVal
      · simp [response, isWrite, bufferRange, SetData.mem_union, SetData.mem_enum]
  unfold memoryStrengthenedInvariant memoryTypeInvariant
  rw [hCtl, hBuf]
  exact ⟨⟨types.1, update_in_function_set _ _ _ _ _ _ ctlTyped (by simp [controllerStates, SetData.mem_enum]),
      update_in_function_set _ _ _ _ _ _ bufTyped types.2⟩,
    busy_requests_after_update policy ctlTyped bufTyped hp busy (by simp [Value.string_injective.eq_iff])⟩

private theorem memory_rsp_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0}) (p : V) (hp : processes.mem p)
    (strong : memoryStrengthenedInvariant coordinate policy ρ processes addresses values s)
    (step : rspStep coordinate policy external s t p) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values t := by
  obtain ⟨_, _, hCtl, unchanged⟩ := step
  have tuple := Graph.tuple_injective (Value.function_injective unchanged)
  simp only [List.cons.injEq, and_true] at tuple
  obtain ⟨⟨memTyped, ctlTyped, bufTyped⟩, busy⟩ := strong
  unfold memoryStrengthenedInvariant memoryTypeInvariant
  rw [tuple.1, hCtl, tuple.2]
  refine ⟨⟨memTyped, update_in_function_set _ _ _ _ _ _ ctlTyped (by simp [controllerStates, SetData.mem_enum]),
    bufTyped⟩, ?_⟩
  intro q hq guard
  rw [apply_update_of_typed_function policy.numeric ctlTyped hp hq] at guard
  by_cases same : q = p
  · simp [same, Value.string_injective.eq_iff] at guard
  · exact busy q hq (by simpa only [ite_eq_right same] using guard)

private theorem memory_bracket_strengthened (coordinate : Nat → BindingId) (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0})
    (strong : memoryStrengthenedInvariant coordinate policy ρ processes addresses values s)
    (step : Action.bracket (memoryINext coordinate policy external ρ processes addresses values)
      (observeMemory coordinate) s t) :
    memoryStrengthenedInvariant coordinate policy ρ processes addresses values t := by
  rcases step with ⟨p, hp, req | step | rsp⟩ | unchanged
  · exact memory_req_strengthened coordinate policy external ρ s t processes addresses values p hp strong req
  · exact memory_do_strengthened coordinate policy ρ s t processes addresses values p hp strong step
  · exact memory_rsp_strengthened coordinate policy external ρ s t processes addresses values p hp strong rsp
  · exact memory_stutter_strengthened coordinate policy ρ s t processes addresses values unchanged strong

/-- The denotation of the anonymous theorem at unit 8 of pinned `InternalMemory`. -/
private theorem internal_memory_type_invariant (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (internalMemoryStatement.toFormula (interpretation policy invalid external) ρ).Sat σ := by
  let coordinate := internalMemoryCoordinate
  let I := interpretation policy invalid external
  let inv := internalMemoryInvariant.toStatePred I ρ
  rw [internal_memory_statement_shape]
  change (((memoryBody coordinate).toFormula I ρ).imp (.always (.state inv))).Holds σ 0
  rw [Formula.holds_imp]
  intro spec
  let init := memoryInitialized coordinate policy invalid ρ
  let next : Action S := memoryINext coordinate policy external ρ processes addresses values
  let f := observeMemory coordinate
  have hInit : init (σ 0) :=
    (memory_init_state_denotation coordinate policy invalid external ρ _).mp spec.1
  have hStep (n : Nat) (hn : 0 ≤ n) : next.bracket f (σ n) (σ (n + 1)) :=
    (memory_bracket_denotation coordinate policy invalid external ρ _ _ processes addresses values proc adr val
      sendBoolean replyBoolean).mp (spec.2 n hn)
  have hStrong := Formula.spec_invariant (init := init) (next := next) (f := f) (.state fun _ => True)
    (memory_init_strengthened coordinate policy invalid ρ · processes addresses values proc adr val)
    (memory_bracket_strengthened coordinate policy external ρ · · processes addresses values) σ
    ⟨hInit, hStep, trivial⟩
  intro n hn
  exact (memory_type_invariant_denotation policy invalid external ρ (σ n) processes addresses values proc adr val).mpr
    (hStrong n hn).1

open Lean in
run_cmd do
  let declarations := [``scope_denotation, ``scalar_denotation, ``union_scope_denotation,
    ``write_through_cache_init_shape, ``write_through_cache_init_denotation,
    ``write_through_cache_req_shape, ``write_through_cache_req_denotation, ``Temporal.lowerAction,
    ``memory_init_denotation, ``memory_request_mem, ``memory_req_denotation, ``memory_do_denotation,
    ``memory_rsp_denotation, ``memory_next_denotation, ``memory_init_state_denotation,
    ``memory_bracket_denotation, ``memory_spec_denotation, ``memory_spec_trace_denotation, ``memory_spec_visible_denotation,
    ``internal_memory_statement_shape, ``memory_type_invariant_denotation, ``memory_init_strengthened,
    ``memory_req_strengthened, ``memory_do_strengthened, ``memory_rsp_strengthened, ``memory_stutter_strengthened,
    ``memory_bracket_strengthened, ``internal_memory_type_invariant,
    ``Booleans.isBoolean_ofProp, ``lowerFormula, ``SetData.mem_union,
    ``Tagged.Policy.setUnion_set, ``Tagged.Policy.setUnion_of_asSet_none]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} temporal replay declarations"
