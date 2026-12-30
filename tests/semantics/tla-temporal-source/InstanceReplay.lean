module

import CachePredicates

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms
import Silmaril.Logic.Temporal.TLA.Data.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs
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

attribute [-simp] Tagged.Policy.holds_eq


private meta abbrev interfaceConstant (i : Nat) : BindingId :=
  .declared ⟨"MemoryInterface", [.unit 1, .member i]⟩

private meta abbrev memInt : BindingId := .declared ⟨"MemoryInterface", [.unit 0, .member 0]⟩
private def visible : BindingId := .declared ⟨"Host", [.unit 0, .member 0]⟩

private meta abbrev signature : ExternalSignature := fun id =>
  if id = interfaceConstant 0 ∨ id = interfaceConstant 1 then some 4 else none

private abbrev CheckedForm := Form signature .collections
private abbrev CheckedTerm := Term signature .collections

private meta abbrev CacheSignature := Sequences.parsedSignature signature
private abbrev CacheTerm := Term CacheSignature .collections
private abbrev CachePredicate := Predicate CacheSignature .collections
private abbrev CacheForm := Form CacheSignature .collections

private def memoryCoordinate (i : Nat) : BindingId := .declared ⟨"Memory", [.unit 1, .body, .binder i]⟩

private meta def internalMemoryCoordinate (i : Nat) : BindingId :=
  .declared ⟨"InternalMemory", [.unit 0, .member i]⟩

private meta def cacheCoordinate (i : Nat) : BindingId :=
  WriteThroughCache.coordinate i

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
  let standards := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let memory := ["MemoryInterface", "InternalMemory", "Memory"].map fun name => (name, name)
  let edges := [(root, root, standards ++ memory),
    ("Naturals", Sequences.naturalsId, []), ("Sequences", Sequences.sequencesId, standards.take 1),
    ("MemoryInterface", "MemoryInterface", []),
    ("InternalMemory", "InternalMemory", memory.take 1), ("Memory", "Memory", memory.take 2)]
  let inputs ← edges.mapM fun (name, id, imports) => do
    let raw ← IO.FS.readFile (dir / (name ++ ".tla"))
    let (_, input) ← IO.ofExcept (parse name raw imports)
    return (id, input)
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

private def checkCacheNextOrigins (registry : CheckedRegistry) : Except String Unit := do
  let root := cacheInitSite.moduleId
  let some m := registry.moduleAt root | throw "missing WriteThroughCache"
  let require (path : Path) (id : BindingId) : Except String Unit :=
    unless (m.referenceAt path).map (·.target) == some id do
      throw s!"unexpected WriteThroughCache declaration at {reprStr path}"
  let next := [Step.unit 16, .body]
  let processor := next ++ [.operand 0]
  let body := processor ++ [.body]
  let address := body ++ [.operand 2]
  let calls := [
    ("Req", 7, body ++ [.operand 0, .operand 0]),
    ("Rsp", 8, body ++ [.operand 0, .operand 1]),
    ("RdMiss", 9, body ++ [.operand 1, .operand 0, .operand 0]),
    ("DoRd", 10, body ++ [.operand 1, .operand 0, .operand 1]),
    ("DoWr", 11, body ++ [.operand 1, .operand 1]),
    ("Evict", 15, address ++ [.body]),
    ("MemQWr", 13, next ++ [.operand 1, .operand 0]),
    ("MemQRd", 14, next ++ [.operand 1, .operand 1])]
  require (processor ++ [.bound 0, .domain]) (interfaceConstant 3)
  require (address ++ [.bound 0, .domain]) (interfaceConstant 4)
  let p := BindingId.declared ⟨root, processor ++ [.bound 0, .binder 0]⟩
  let a := BindingId.declared ⟨root, address ++ [.bound 0, .binder 0]⟩
  -- As with the safety references below, use forM to avoid the cost of
  -- elaborating a tuple pattern in a for loop over a literal list.
  calls.forM fun (name, unit, path) => do
    let id := BindingId.declared ⟨root, [.unit unit]⟩
    unless (m.bindingAt (.ident name)).map (·.id) == some id do
      throw s!"unexpected original declaration for {name}"
    require path id
    if name != "MemQWr" && name != "MemQRd" then
      require (path ++ [.argument 0]) p
    if name == "Evict" then require (path ++ [.argument 1]) a
  let _ ← checkCacheMember registry ⟨root, [.unit 8, .body, .operand 0]⟩
    (.declared ⟨"InternalMemory", [.unit 5]⟩) 1

-- Link the behavior and state-predicate certificates to the first root theorem.
private def checkCacheSafetyStatement (registry : CheckedRegistry) : Except String Unit := do
  let some root := registry.moduleAt cacheInitSite.moduleId | throw "missing WriteThroughCache"
  let body := [Step.unit 18, .body]
  let statement : Option Surface.ModuleUnit := root.source.bind (·.units[18]?)
  let some (.theoremDecl ⟨none, .expr (.infix (.symbol "=>")
      (.ref (.operator (.ident "Spec")) [] []) (.prefix .always (.infix (.symbol "/\\")
        (.ref (.operator (.ident "TypeInvariant")) [] [])
        (.ref (.operator (.ident "Coherence")) [] [])))), none⟩) := statement
    | throw "expected the original anonymous WriteThroughCache safety theorem at unit 18"
  let refs := [(body ++ [.operand 0], 17), (body ++ [.operand 1, .operand 0, .operand 0], 5),
    (body ++ [.operand 1, .operand 0, .operand 1], 6)]
  refs.forM fun (path, unit) => do
    unless (root.referenceAt path).map (·.target) == some (.declared ⟨cacheInitSite.moduleId, [.unit unit]⟩) do
      throw s!"unexpected safety theorem reference at {reprStr path}"

private def predecessorScope (dir : System.FilePath) : IO (ScopedExpr CacheSignature .collections) := do
  let standards := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let inputs ← standards.mapM fun (name, id) => do
    let (_, input) ← IO.ofExcept (parse name (← IO.FS.readFile (dir / (name ++ ".tla"))) standards)
    return (id, input)
  let view ← IO.ofExcept <| parse "ProfileView" r#"
---- MODULE ProfileView ----
EXTENDS Naturals, Sequences
VARIABLES q, b
View == LET f[i \in 0..Len(q)] ==
          IF i = 0 THEN b ELSE IF q[i][2].op = "Rd" THEN f[i-1]
            ELSE [f[i-1] EXCEPT ![q[i][2].adr] = q[i][2].val]
        IN f[Len(q)]
====
"# standards
  let host ← IO.ofExcept (parse "ProfileScope" r"
---- MODULE ProfileScope ----
VARIABLE cell
I(x) == INSTANCE ProfileView WITH q <- x, b <- cell
Probe == \EE h : \E r : [][(\E i \in {r} : LET f == i IN (I(h)!View)' = f)]_<<h,cell>>
Bad == [][(I(<<cell>>)!View)' = cell]_cell
====
" [("ProfileView", "ProfileView")])
  let registry ← IO.ofExcept ((resolveWith .namedFunctionInstanceSyntax (host :: view :: inputs)
    "ProfileScope").mapError reprStr)
  let select := fun i => lowerFormulaWithPredecessor registry [] signature 96
    (.declared ⟨"ProfileScope", [.unit i]⟩)
  let probe ← IO.ofExcept ((select 2).mapError reprStr)
  let .flexQuant .exists coordinate (.rigidQuant .exists 0 none (.alwaysBracket (.data e) [hiddenObs, cell])) :=
    probe.form | throw (IO.userError "unexpected predecessor scope")
  let .flexible observed := hiddenObs.term | throw (IO.userError "missing hidden coordinate")
  let .flexible captured := cell.term | throw (IO.userError "missing captured cell")
  unless coordinate == .declared ⟨"ProfileScope", [.unit 2, .body, .binder 0]⟩ &&
      observed == coordinate && captured == .declared ⟨"ProfileScope", [.unit 0, .member 0]⟩ do
    throw (IO.userError "unexpected scope observation identities")
  let .error (.data ⟨site, .unsupported .letDeclaration⟩) := select 3
    | throw (IO.userError "expected rejection of a non-coordinate queue substitution")
  unless site == ⟨"ProfileView", [.unit 1, .body]⟩ do
    throw (IO.userError "unexpected predecessor rejection site")
  return e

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
private partial def quoteData {sig : ExternalSignature} (flexible : BindingId → Lean.Expr)
    (term : Term sig .collections) (qSig : Lean.Expr := mkConst ``signature) :
    Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[qSig, mkConst ``Fragment.collections] ++ fields)
  let type := node ``DataElab.Term #[]
  let quote := fun term => quoteData flexible term qSig
  let quoteTerms := fun items => do Meta.mkListLit type (← items.mapM quote)
  let proof ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .flexible id => return node ``Term.flexible #[flexible id]
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .numeral n => return node ``Term.numeral #[toExpr n]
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
    let expected ← Meta.mkEq (mkApp qSig key) (toExpr (some arity))
    let admitted ← Elab.Term.elabTerm (← `(by
      first
      | exact ite_eq_left (Or.inl rfl)
      | exact ite_eq_left (Or.inr rfl)
      | decide +kernel
      | simp [CacheSignature, Sequences.parsedSignature, Sequences.parsedOperatorAt, Sequences.parsedLenId,
          Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.sequencesId, Sequences.revision,
          List.lookup, Sequences.Operator.arity, Tagged.NumericPrimitive.arity, Data.Tagged.SequenceOp.arity,
          signature, interfaceConstant])) (some expected)
    return node ``Term.external #[key, toExpr arity, admitted, ← quoteTerms args]
  | .choose slot bound body =>
    let bound ← match bound with
      | none => pure (mkApp (mkConst ``Option.none [0]) type)
      | some range => Meta.mkAppM ``Option.some #[← quote range]
    return node ``Term.choose #[toExpr slot, bound, ← quote body]
  | .graphDomain _ operand => return node ``Term.graphDomain #[proof, ← quote operand]
  | .cases [(guard, result)] none =>
    let arm ← Meta.mkAppM ``Prod.mk #[← quote guard, ← quote result]
    let arms ← Meta.mkListLit (← Meta.inferType arm) [arm]
    return node ``Term.cases #[arms, mkApp (mkConst ``Option.none [0]) type]
  | _ => throwError "unexpected replayed data term: {reprStr term}"

private def quoteScoped {sig : ExternalSignature} (flexible : BindingId → Lean.Expr)
    (e : ScopedExpr sig .collections) (qSig : Lean.Expr := mkConst ``signature) :
    Elab.Term.TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteData flexible e.term qSig, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePredicate {sig : ExternalSignature} (flexible : BindingId → Lean.Expr)
    (qSig : Lean.Expr := mkConst ``signature) : Predicate sig .collections → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped flexible e qSig]
  | .binary op p q => do
    Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePredicate flexible qSig p, ← quotePredicate flexible qSig q]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Predicate) qSig (mkConst ``Fragment.collections)
    Meta.mkAppM ``Predicate.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM (quotePredicate flexible qSig))]
  | _ => throwError "unexpected replayed predicate"

private partial def quoteForm {sig : ExternalSignature} (flexible : BindingId → Lean.Expr)
    (qSig : Lean.Expr := mkConst ``signature) : Form sig .collections → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePredicate flexible qSig p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm flexible qSig p, ← quoteForm flexible qSig q]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Form) qSig (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM (quoteForm flexible qSig))]
  | .flexQuant kind id p => do Meta.mkAppM ``Form.flexQuant #[toExpr kind, toExpr id, ← quoteForm flexible qSig p]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm flexible qSig p]
  | .alwaysBracket p obs => do
    let type := mkApp2 (mkConst ``ScopedExpr) qSig (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.alwaysBracket #[← quotePredicate flexible qSig p, ← Meta.mkListLit type (← obs.mapM (fun e => quoteScoped flexible e qSig))]
  | _ => throwError "unexpected replayed formula"

end

private noncomputable def cacheNext : CachePredicate := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned WriteThroughCache fixture directory is required"
  let registry ← cacheGraph dir
  Lean.ofExcept (checkCacheNextOrigins registry)
  let checked ← Lean.ofExcept ((lowerActionWithPredecessor registry [] signature 96
    (.declared ⟨cacheInitSite.moduleId, [.unit 16]⟩)).mapError reprStr)
  let _ ← Lean.ofExcept ((lowerFormulaWithPredecessor registry [] signature 96
    (.declared ⟨cacheInitSite.moduleId, [.unit 5]⟩)).mapError reprStr)
  quotePredicate Lean.toExpr (Lean.mkConst ``CacheSignature) checked.predicate

private noncomputable def cacheSpec : CacheForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned WriteThroughCache fixture directory is required"
  let registry ← cacheGraph dir
  Lean.ofExcept (checkCacheSafetyStatement registry)
  let checked ← Lean.ofExcept ((lowerFormulaWithPredecessor registry [] signature 96
    (.declared ⟨cacheInitSite.moduleId, [.unit 17]⟩)).mapError reprStr)
  quoteForm Lean.toExpr (Lean.mkConst ``CacheSignature) checked.form

private noncomputable def cacheScopeProbe : ScopedExpr CacheSignature .collections := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned standard fixture directory is required"
  let e ← predecessorScope dir
  quoteScoped Lean.toExpr e (Lean.mkConst ``CacheSignature)

private noncomputable def cacheInit : CacheForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned WriteThroughCache fixture directory is required"
  let registry ← cacheGraph dir
  let checked ← Lean.ofExcept ((lowerFormulaWithPredecessor registry [] signature 96
    (.declared cacheInitSite)).mapError reprStr)
  quoteForm Lean.toExpr (Lean.mkConst ``CacheSignature) checked.form

private noncomputable def memoryInit : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  quoteForm Lean.toExpr (Lean.mkConst ``signature) (← Lean.ofExcept (memorySlice registry))

private noncomputable def memorySpec : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let spec ← Lean.ofExcept (checkedMemorySpec registry)
  Lean.logInfo "Full original Memory.Spec lowered with IInit, INext and all three hidden variables"
  quoteForm Lean.toExpr (Lean.mkConst ``signature) spec

private noncomputable def writeThroughCacheInit : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← cacheGraph dir
  quoteForm Lean.toExpr (Lean.mkConst ``signature) (← Lean.ofExcept (checkedCacheInit registry))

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
    | none => Lean.toExpr id) (Lean.mkConst ``signature) body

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
  quoteForm Lean.toExpr (Lean.mkConst ``signature) checked.form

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
  quoteForm Lean.toExpr (Lean.mkConst ``signature) (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 2]⟩))))

private noncomputable def scalarControl : CheckedForm := by_elab
  quoteForm Lean.toExpr (Lean.mkConst ``signature) (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 5]⟩))))

private noncomputable def unionControl : CheckedForm := by_elab
  quoteForm Lean.toExpr (Lean.mkConst ``signature) (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 8]⟩))))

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

private structure CacheBranches where
  req : CacheTerm
  rsp : CacheTerm
  rdMiss : CacheTerm
  doRd : CacheTerm
  doWr : CacheTerm
  evict : CacheTerm
  memQWr : ScopedExpr CacheSignature .collections
  memQRd : ScopedExpr CacheSignature .collections

private noncomputable def splitCacheNext : CachePredicate → Option CacheBranches
  | .junction .disjunction [.data ⟨.bounded _ (.quant .exists) [([.name 0], .rigid _)]
      (.junction .disjunction [.logic .or req rsp, .logic .or (.logic .or rdMiss doRd) doWr,
        .bounded _ (.quant .exists) [([.name 28], .rigid _)] evict]), [], _⟩,
      .binary .or (.data memQWr) (.data memQRd)] =>
    some ⟨req, rsp, rdMiss, doRd, doWr, evict, memQWr, memQRd⟩
  | _ => none

private noncomputable abbrev cacheBranches : CacheBranches := (splitCacheNext cacheNext).get (by rfl)

private noncomputable def cacheProcessorBody : CacheTerm :=
  .junction .disjunction [
    .logic .or cacheBranches.req cacheBranches.rsp,
    .logic .or (.logic .or cacheBranches.rdMiss cacheBranches.doRd) cacheBranches.doWr,
    .bounded rfl (.quant .exists) [([.name 28], .rigid (interfaceConstant 4))] cacheBranches.evict]

private noncomputable def cacheProcessor : ScopedExpr CacheSignature .collections :=
  ⟨.bounded rfl (.quant .exists) [([.name 0], .rigid (interfaceConstant 3))] cacheProcessorBody, [], by rfl⟩

private noncomputable def cacheObservationIds : List BindingId :=
  [memInt, cacheCoordinate 0, cacheCoordinate 2, cacheCoordinate 1, cacheCoordinate 3, cacheCoordinate 4]

private noncomputable def cacheSpecObservation : Observation CacheSignature .collections :=
  cacheObservationIds.map fun id => ⟨.flexible id, [], rfl⟩

private theorem write_through_cache_next_shape :
    cacheNext = .junction .disjunction [.data cacheProcessor,
      .binary .or (.data cacheBranches.memQWr) (.data cacheBranches.memQRd)] :=
  rfl

private theorem write_through_cache_spec_shape :
    cacheSpec = .binary .and cacheInit (.alwaysBracket cacheNext cacheSpecObservation) :=
  rfl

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

private theorem eval_conjunction {sig : ExternalSignature} (ops : CollectionOperations V) (B : Booleans V)
    (external : ExternalInterpretation V sig) (v : Valuation V) (w : Nat → V) (t : S)
    (items : List (Term sig .collections))
    (h : ∀ value ∈ Term.evalList ops B external v items w t, B.IsBoolean value) :
    Term.eval ops B external v (.junction .conjunction items) w t =
      B.ofProp (∀ value ∈ Term.evalList ops B external v items w t, B.holds value) :=
  conjunction_value B _ h

private theorem eval_exists_name {sig : ExternalSignature} (ops : CollectionOperations V) (B : Booleans V)
    (external : ExternalInterpretation V sig) (v : Valuation V) (w : Nat → V) (t : S)
    (slot : Nat) (bound body : Term sig .collections) :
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

private noncomputable def cacheInterpretation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) :
    Interpretation V CacheSignature .collections :=
  ⟨policy.collectionOperations invalid, policy.booleans, Sequences.parsedExternal policy seq external⟩

private def DisjunctionPolicy (policy : Tagged.Policy) : Prop :=
  (∀ values, ¬ (policy.invalidBoolean (.binary .or) values).isTrue) ∧
  (∀ values, ¬ (policy.invalidBoolean (.junction .disjunction) values).isTrue)

open Classical in
private theorem holds_binary_or (policy : Tagged.Policy) (h : DisjunctionPolicy policy) (v w : V) :
    (Logic.or.eval policy.booleans v w).isTrue ↔ v.isTrue ∨ w.isTrue := by
  change (Logic.or.eval policy.booleans v w).isTrue ↔ v = .boolean true ∨ w = .boolean true
  let B := policy.booleans
  change (Logic.or.eval B v w).isTrue ↔ v = B.trueValue ∨ w = B.trueValue
  simp only [Logic.eval]
  by_cases absorbing : v = B.trueValue ∨ w = B.trueValue
  · rw [ite_eq_left absorbing]
    exact ⟨fun _ => absorbing, fun _ => B.holds_true⟩
  rw [ite_eq_right absorbing]
  split
  · exact B.holds_ofProp _
  · exact iff_of_false (h.1 _) absorbing

open Classical in
private theorem holds_disjunction (policy : Tagged.Policy) (h : DisjunctionPolicy policy) (values : List V) :
    (if policy.booleans.trueValue ∈ values then policy.booleans.trueValue
      else if ∀ v ∈ values, policy.booleans.IsBoolean v then policy.booleans.falseValue
      else policy.booleans.invalid (.junction .disjunction) values).isTrue ↔
      policy.booleans.trueValue ∈ values := by
  by_cases present : policy.booleans.trueValue ∈ values
  · rw [ite_eq_left present]
    exact ⟨fun _ => present, fun _ => policy.booleans.holds_true⟩
  rw [ite_eq_right present]
  split
  · exact iff_of_false policy.booleans.not_holds_false present
  · exact iff_of_false (h.2 _) present

private noncomputable def cacheEval (I : Interpretation V CacheSignature .collections)
    (ρ : RigidEnv V) (s t : S) (w : Nat → V) (term : CacheTerm) : V :=
  term.eval I.data I.booleans I.external ⟨ρ, s⟩ w t

private noncomputable def cacheWitnesses : Nat → V := fun _ => .set (SetData.enum [])

private noncomputable def cacheBranchDisjunction (I : Interpretation V CacheSignature .collections)
    (ρ : RigidEnv V) (s t : S) : Prop :=
  let b := cacheBranches
  let atProcessor := fun p => withWitness cacheWitnesses 0 p
  let step := fun term p => I.booleans.holds (cacheEval I ρ s t (atProcessor p) term)
  (∃ p, p.mem (ρ (interfaceConstant 3)) ∧
    (step b.req p ∨ step b.rsp p ∨ step b.rdMiss p ∨ step b.doRd p ∨ step b.doWr p ∨
      ∃ a, a.mem (ρ (interfaceConstant 4)) ∧
        I.booleans.holds (cacheEval I ρ s t (withWitness (atProcessor p) 28 a) b.evict))) ∨
    (Predicate.data b.memQWr).toAction I ρ s t ∨ (Predicate.data b.memQRd).toAction I ρ s t

private theorem cache_next_branches (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (s t : S) (h : DisjunctionPolicy policy) :
    let I := cacheInterpretation policy invalid seq external
    cacheNext.toAction I ρ s t ↔ cacheBranchDisjunction I ρ s t := by
  classical
  let I := cacheInterpretation policy invalid seq external
  have binary := holds_binary_or policy h
  have junction := holds_disjunction policy h
  rw [write_through_cache_next_shape]
  let values := Predicate.evalListIn I ρ cacheWitnesses id
    [.data cacheProcessor, .binary .or (.data cacheBranches.memQWr) (.data cacheBranches.memQRd)] s t
  change (if policy.booleans.trueValue ∈ values then policy.booleans.trueValue
    else if ∀ v ∈ values, policy.booleans.IsBoolean v then policy.booleans.falseValue
    else policy.booleans.invalid (.junction .disjunction) values).isTrue ↔ _
  rw [junction]
  simp only [values, Predicate.evalListIn, Predicate.evalIn, List.mem_cons, List.not_mem_nil, or_false]
  rw [eq_comm (a := policy.booleans.trueValue), eq_comm (a := policy.booleans.trueValue)]
  change _ = policy.booleans.trueValue ∨
    (Logic.or.eval policy.booleans _ _).isTrue ↔ _
  rw [binary]
  unfold cacheBranchDisjunction
  refine or_congr ?_ Iff.rfl
  change I.booleans.holds (cacheEval I ρ s t cacheWitnesses cacheProcessor.term) ↔ _
  unfold cacheProcessor cacheEval
  rw [eval_exists_name, Booleans.holds_ofProp]
  change (∃ p, p.mem (ρ (interfaceConstant 3)) ∧
    (cacheEval I ρ s t (withWitness cacheWitnesses 0 p) cacheProcessorBody).isTrue) ↔ _
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  let w := withWitness cacheWitnesses 0 p
  let values := Term.evalList I.data I.booleans I.external ⟨ρ, s⟩
    [.logic .or cacheBranches.req cacheBranches.rsp,
      .logic .or (.logic .or cacheBranches.rdMiss cacheBranches.doRd) cacheBranches.doWr,
      .bounded rfl (.quant .exists) [([.name 28], .rigid (interfaceConstant 4))] cacheBranches.evict] w t
  change (if policy.booleans.trueValue ∈ values then policy.booleans.trueValue
    else if ∀ v ∈ values, policy.booleans.IsBoolean v then policy.booleans.falseValue
    else policy.booleans.invalid (.junction .disjunction) values).isTrue ↔ _
  rw [junction]
  simp only [values, Term.evalList, List.mem_cons, List.not_mem_nil, or_false]
  rw [eq_comm (a := policy.booleans.trueValue), eq_comm (a := policy.booleans.trueValue),
    eq_comm (a := policy.booleans.trueValue)]
  change (Logic.or.eval policy.booleans _ _).isTrue ∨
    (Logic.or.eval policy.booleans _ _).isTrue ∨
    (cacheEval I ρ s t w (.bounded rfl (.quant .exists)
      [([.name 28], .rigid (interfaceConstant 4))] cacheBranches.evict)).isTrue ↔ _
  simp only [Term.eval, binary]
  rw [show (cacheEval I ρ s t w (.bounded rfl (.quant .exists)
      [([.name 28], .rigid (interfaceConstant 4))] cacheBranches.evict)).isTrue ↔
        ∃ a, a.mem (ρ (interfaceConstant 4)) ∧
          (cacheEval I ρ s t (withWitness w 28 a) cacheBranches.evict).isTrue from by
      change I.booleans.holds (cacheEval I ρ s t w _) ↔ _
      unfold cacheEval
      rw [eval_exists_name, Booleans.holds_ofProp]
      rfl]
  simp only [show I.booleans = policy.booleans from rfl, binary, or_assoc]
  rfl

private theorem cache_req_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (s t : S) (p : V) (addresses values : SetData.{0})
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external)) :
    (cacheEval (cacheInterpretation policy invalid seq external) ρ s t
      (withWitness cacheWitnesses 0 p) cacheBranches.req).isTrue ↔
    reqStep cacheCoordinate policy external addresses values s t p ∧
      Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
        Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)] := by
  exact write_through_cache_req_denotation policy invalid external ρ s t cacheWitnesses p addresses values
    adr val sendBoolean

private theorem cache_rsp_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (s t : S) (p : V) (replyBoolean : BooleanInterface policy (reply external)) :
    (cacheEval (cacheInterpretation policy invalid seq external) ρ s t
      (withWitness cacheWitnesses 0 p) cacheBranches.rsp).isTrue ↔
    rspStep cacheCoordinate policy external s t p ∧
      Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
        Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)] := by
  change policy.booleans.holds (Logic.and.eval policy.booleans
    (evalMemory policy invalid external ρ s t (withWitness cacheWitnesses 0 p)
      (memoryBranches cacheCoordinate).rsp)
    (policy.booleans.ofProp (_ = _))) ↔ _
  have rsp := memory_rsp_denotation cacheCoordinate policy invalid external ρ s t cacheWitnesses p replyBoolean
  change evalMemory policy invalid external ρ s t (withWitness cacheWitnesses 0 p)
    (memoryBranches cacheCoordinate).rsp = _ at rsp
  rw [rsp, and_ofProp, Booleans.holds_ofProp]
  rfl

open NamedFunctions.Source in
private noncomputable def cachePredecessor : Predecessor :=
  ⟨⟨"WriteThroughCache", [.unit 12, .body, .letDecl 0]⟩, 3, 4, 5,
    cacheCoordinate 4, cacheCoordinate 0, by decide, by decide⟩

private noncomputable def cacheHead : CacheTerm := .index rfl (.flexible (cacheCoordinate 4)) (.numeral 1)
private noncomputable def cacheRequest : CacheTerm := .index rfl cacheHead (.numeral 2)
private noncomputable def cacheField (field : String) : CacheTerm :=
  .index rfl cacheRequest (.string rfl field)

private noncomputable def queueGuard (op : String) : CacheTerm :=
  .logic .and (.eq true (.flexible (cacheCoordinate 4)) (.tuple rfl []))
    (.eq false (cacheField "op") (.string rfl op))

private noncomputable def queueTail (term : CacheTerm) : Option CacheTerm :=
  match term with
  | .junction .conjunction [_, .eq false _ rhs@(.cases [_] none), _, _]
  | .junction .conjunction [_, _, .eq false _ rhs@(.cases [_] none), _] => some rhs
  | _ => none

private noncomputable abbrev readTail := (queueTail cacheBranches.memQRd.term).get (by rfl)
private noncomputable abbrev writeTail := (queueTail cacheBranches.memQWr.term).get (by rfl)

private noncomputable def tailOrigin : CacheTerm → Option Site
  | .cases [(_, .function _ origin _ _ _ _)] none => some origin
  | _ => none

private theorem cache_tail_origins :
    let origin := some (⟨Sequences.sequencesId, [.unit 6, .body, .arm 0, .operand 1]⟩ : Site)
    tailOrigin readTail = origin ∧ tailOrigin writeTail = origin :=
  ⟨rfl, rfl⟩

private noncomputable def queueAssignment (site : Site) (tail : CacheTerm) : CacheTerm :=
  .eq false (.prime site (.flexible (cacheCoordinate 4))) tail

private noncomputable def queueFrame (site : Site) (ids : List BindingId) : CacheTerm :=
  let frame := Term.tuple rfl (ids.map .flexible)
  .eq false (.prime site frame) frame

private noncomputable def readFrameIds : List BindingId :=
  [memInt, cacheCoordinate 0, cacheCoordinate 2, cacheCoordinate 1]

private noncomputable def writeFrameIds : List BindingId :=
  [memInt, cacheCoordinate 2, cacheCoordinate 1, cacheCoordinate 3]

private noncomputable def queueReadUpdate (value : CacheTerm) : CacheTerm :=
  .eq false (.prime ⟨"WriteThroughCache", [.unit 14, .body, .body, .operand 2, .operand 0]⟩
      (.flexible (cacheCoordinate 3)))
    (.except rfl (.flexible (cacheCoordinate 3))
      [(2, [.index rfl cacheHead (.numeral 1), cacheField "adr"], .index rfl value (cacheField "adr"))])

private noncomputable def queueWriteUpdate : CacheTerm :=
  .eq false (.prime ⟨"WriteThroughCache", [.unit 13, .body, .body, .operand 1, .operand 0]⟩
      (.flexible (cacheCoordinate 0)))
    (.except rfl (.flexible (cacheCoordinate 0)) [(0, [cacheField "adr"], cacheField "val")])

open NamedFunctions.Source in
private theorem cache_memq_shapes :
    cacheBranches.memQRd.term = .junction .conjunction [
      queueGuard "Rd",
      queueAssignment ⟨"WriteThroughCache", [.unit 14, .body, .body, .operand 1, .operand 0]⟩ readTail,
      queueReadUpdate (cachePredecessor.termWith (parsedOperators signature)),
      queueFrame ⟨"WriteThroughCache", [.unit 14, .body, .body, .operand 3]⟩ readFrameIds] ∧
    cacheBranches.memQWr.term = .junction .conjunction [
      queueGuard "Wr",
      queueWriteUpdate,
      queueAssignment ⟨"WriteThroughCache", [.unit 13, .body, .body, .operand 2, .operand 0]⟩ writeTail,
      queueFrame ⟨"WriteThroughCache", [.unit 13, .body, .body, .operand 3]⟩ writeFrameIds] :=
  ⟨rfl, rfl⟩

private noncomputable def syntheticQueue : BindingId := .declared ⟨"ProfileScope", [.unit 2, .body, .binder 0]⟩
private noncomputable def syntheticBase : BindingId := .declared ⟨"ProfileScope", [.unit 0, .member 0]⟩

open NamedFunctions.Source in
private noncomputable def scopePredecessor : Predecessor :=
  ⟨⟨"ProfileView", [.unit 1, .body, .letDecl 0]⟩, 2, 3, 4, syntheticQueue, syntheticBase,
    by decide, by decide⟩

open NamedFunctions.Source in
private theorem cache_predecessor_scope_shape :
    cacheScopeProbe.term = .bounded rfl (.quant .exists) [([.name 1], .enum [.witness 0])]
      (.eq false (.prime ⟨"ProfileScope", [.unit 2, .body, .body, .body, .operand 0,
        .operand 0, .body, .body, .operand 0]⟩ (scopePredecessor.termWith (parsedOperators signature)))
        (.witness 1)) ∧ cacheScopeProbe.slots = [0] :=
  ⟨rfl, rfl⟩

open NamedFunctions.Source in
private theorem cache_predecessor_scope_denotation (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (seq : SequencePolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S) (w : Nat → V)
    (entries : List V) (h : t syntheticQueue = .tuple entries) :
    (cacheScopeProbe.eval (cacheInterpretation policy invalid seq external) ρ w s t).isTrue ↔
      NamedFunctions.vmem policy.numeric (t syntheticBase) entries = w 0 := by
  change policy.booleans.holds
    (cacheEval (cacheInterpretation policy invalid seq external) ρ s t w cacheScopeProbe.term) ↔ _
  rw [cache_predecessor_scope_shape.1]
  simp only [cacheEval, cacheInterpretation]
  rw [eval_exists_name, Booleans.holds_ofProp]
  have value (x : V) := scopePredecessor.eval_parsed_eq_vmem policy invalid seq
    policy.numeric external ⟨ρ, t, t⟩ (withWitness w 1 x) entries h
  -- The CHOOSE body reads the target, and the other operand is the LET-bound witness.
  simp only [Term.eval, Term.evalList, Tagged.Policy.collectionOperations, Tagged.Policy.operations,
    Value.mem_set, SetData.mem_enum, List.mem_singleton, Bool.false_eq_true, ite_false,
    Booleans.holds_ofProp, withWitness, ite_true]
  change (∃ x, x = w 0 ∧
    (scopePredecessor.termWith (parsedOperators signature)).eval (policy.collectionOperations invalid)
      policy.booleans (Sequences.parsedExternal policy seq external) ⟨ρ, t⟩
      (withWitness w 1 x) t = x) ↔ _
  simp only [value, exists_eq_left]
  rfl

private noncomputable def queueEntry (graph : Unspecified) (s : S) : V :=
  (s (cacheCoordinate 4)).apply graph (.integer 1)

private noncomputable def queueField (graph : Unspecified) (s : S) (field : String) : V :=
  ((queueEntry graph s).apply graph (.integer 2)).apply graph (.string field)

private theorem cache_queue_guard (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (s t : S) (op : String) :
    cacheEval (cacheInterpretation policy invalid seq external) ρ s t cacheWitnesses (queueGuard op) =
      policy.booleans.ofProp (s (cacheCoordinate 4) ≠ .tuple [] ∧
        queueField policy.numeric s "op" = .string op) := by
  change Logic.and.eval policy.booleans (policy.booleans.ofProp (_ ≠ _))
    (policy.booleans.ofProp (_ = _)) = _
  rw [and_ofProp]
  rfl

private noncomputable def MemQWrStep (I : Interpretation V CacheSignature .collections)
    (graph : Unspecified) (ρ : RigidEnv V) (s t : S) : Prop :=
  let field := queueField graph s
  (s (cacheCoordinate 4) ≠ .tuple [] ∧ field "op" = .string "Wr") ∧
  t (cacheCoordinate 0) = (s (cacheCoordinate 0)).update graph (field "adr") (field "val") ∧
  t (cacheCoordinate 4) = cacheEval I ρ s t cacheWitnesses writeTail ∧
  Value.tuple (writeFrameIds.map t) = Value.tuple (writeFrameIds.map s)

private noncomputable def MemQRdStep (I : Interpretation V CacheSignature .collections)
    (graph : Unspecified) (ρ : RigidEnv V) (s t : S) (entries : List V) : Prop :=
  let p := (queueEntry graph s).apply graph (.integer 1)
  let a := queueField graph s "adr"
  let view := NamedFunctions.vmem graph (s (cacheCoordinate 0)) entries
  (s (cacheCoordinate 4) ≠ .tuple [] ∧ queueField graph s "op" = .string "Rd") ∧
  t (cacheCoordinate 4) = cacheEval I ρ s t cacheWitnesses readTail ∧
  t (cacheCoordinate 3) = (s (cacheCoordinate 3)).updatePath graph [p, a] (fun _ => view.apply graph a) ∧
  Value.tuple (readFrameIds.map t) = Value.tuple (readFrameIds.map s)

private theorem cache_memqwr_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S) :
    let I := cacheInterpretation policy invalid seq external
    (Predicate.data cacheBranches.memQWr).toAction I ρ s t ↔ MemQWrStep I policy.numeric ρ s t := by
  classical
  let _ : Nonempty V := ⟨.boolean true⟩
  change policy.booleans.holds (cacheEval (cacheInterpretation policy invalid seq external) ρ s t cacheWitnesses cacheBranches.memQWr.term) ↔ _
  rw [cache_memq_shapes.2]
  simp only [cacheEval, cacheInterpretation]
  rw [eval_conjunction]
  · have guard := cache_queue_guard policy invalid seq external ρ s t "Wr"
    simp only [cacheEval, cacheInterpretation] at guard
    simp only [Term.evalList, guard, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, Booleans.holds_ofProp]
    simp only [queueWriteUpdate, queueAssignment, queueFrame, Term.eval,
      Bool.false_eq_true, ite_false, Booleans.holds_ofProp]
    rfl
  · have guard := cache_queue_guard policy invalid seq external ρ s t "Wr"
    simp only [cacheEval, cacheInterpretation] at guard
    simp only [Term.evalList, guard, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, Booleans.isBoolean_ofProp, true_and]
    simp only [queueWriteUpdate, queueAssignment, queueFrame, Term.eval,
      Bool.false_eq_true, ite_false, Booleans.isBoolean_ofProp, and_true]

open NamedFunctions.Source in
private theorem cache_memqrd_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (entries : List V) (h : s (cacheCoordinate 4) = .tuple entries) :
    let I := cacheInterpretation policy invalid seq external
    (Predicate.data cacheBranches.memQRd).toAction I ρ s t ↔ MemQRdStep I policy.numeric ρ s t entries := by
  classical
  let _ : Nonempty V := ⟨.boolean true⟩
  change policy.booleans.holds (cacheEval (cacheInterpretation policy invalid seq external) ρ s t cacheWitnesses cacheBranches.memQRd.term) ↔ _
  rw [cache_memq_shapes.1]
  have view (w : Nat → V) := cachePredecessor.eval_parsed_eq_vmem policy invalid seq policy.numeric
    external ⟨ρ, s, t⟩ w entries h
  have guard := cache_queue_guard policy invalid seq external ρ s t "Rd"
  simp only [cacheEval, cacheInterpretation] at guard
  simp only [cacheEval, cacheInterpretation]
  rw [eval_conjunction]
  · simp only [Term.evalList, guard, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true, Booleans.holds_ofProp]
    simp only [queueAssignment, queueFrame, Term.eval,
      Bool.false_eq_true, ite_false, Booleans.holds_ofProp]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    simp only [queueReadUpdate, Term.eval, Bool.false_eq_true, ite_false, Booleans.holds_ofProp,
      Term.evalClauses]
    change t (cacheCoordinate 3) = (s (cacheCoordinate 3)).updatePath policy.numeric _ (fun old =>
      (((cachePredecessor.termWith (parsedOperators signature)).eval
        (policy.collectionOperations invalid) policy.booleans (Sequences.parsedExternal policy seq external)
        ⟨ρ, s⟩ (withWitness cacheWitnesses 2 old) t).apply policy.numeric (queueField policy.numeric s "adr"))) ↔ _
    simp only [view]
    rfl
  · simp only [Term.evalList, guard, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, Booleans.isBoolean_ofProp, true_and]
    simp only [queueReadUpdate, queueAssignment, queueFrame, Term.eval,
      Bool.false_eq_true, ite_false, Booleans.isBoolean_ofProp, and_true]

private noncomputable def cacheEndpointStep (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    (s t : S) (addresses values : SetData.{0}) (entries : List V) : Prop :=
  let I := cacheInterpretation policy invalid seq external
  let b := cacheBranches
  let step := fun term p => (cacheEval I ρ s t (withWitness cacheWitnesses 0 p) term).isTrue
  let sameCache := Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
    Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)]
  (∃ p, p.mem (ρ (interfaceConstant 3)) ∧
    ((reqStep cacheCoordinate policy external addresses values s t p ∧ sameCache) ∨
      (rspStep cacheCoordinate policy external s t p ∧ sameCache) ∨
      step b.rdMiss p ∨ step b.doRd p ∨ step b.doWr p ∨
      ∃ a, a.mem (ρ (interfaceConstant 4)) ∧
        (cacheEval I ρ s t (withWitness (withWitness cacheWitnesses 0 p) 28 a) b.evict).isTrue)) ∨
  MemQWrStep I policy.numeric ρ s t ∨ MemQRdStep I policy.numeric ρ s t entries

private theorem write_through_cache_next_endpoints (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (seq : SequencePolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (addresses values : SetData.{0}) (entries : List V)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (queue : s (cacheCoordinate 4) = .tuple entries)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) (h : DisjunctionPolicy policy) :
    cacheNext.toAction (cacheInterpretation policy invalid seq external) ρ s t ↔
      cacheEndpointStep policy invalid seq external ρ s t addresses values entries := by
  refine (cache_next_branches policy invalid seq external ρ s t h).trans ?_
  let I := cacheInterpretation policy invalid seq external
  have wr : (Predicate.data cacheBranches.memQWr).toAction I ρ s t ↔ MemQWrStep I policy.numeric ρ s t :=
    cache_memqwr_endpoints policy invalid seq external ρ s t
  have rd : (Predicate.data cacheBranches.memQRd).toAction I ρ s t ↔ MemQRdStep I policy.numeric ρ s t entries :=
    cache_memqrd_endpoints policy invalid seq external ρ s t entries queue
  unfold cacheBranchDisjunction cacheEndpointStep
  refine or_congr (exists_congr fun p => and_congr_right fun _ => ?_) (or_congr wr rd)
  exact or_congr (cache_req_endpoints policy invalid seq external ρ s t p addresses values adr val sendBoolean)
    (or_congr (cache_rsp_endpoints policy invalid seq external ρ s t p replyBoolean) Iff.rfl)

private noncomputable def cacheInitialized (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (s : S) : Prop :=
  let ops := policy.collectionOperations invalid
  let noVal := policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))
  memoryInitialized cacheCoordinate policy invalid ρ s ∧
    s (cacheCoordinate 3) = ops.function (ρ (interfaceConstant 3))
      (fun _ => ops.function (ρ (interfaceConstant 4)) (fun _ => noVal)) ∧
    s (cacheCoordinate 4) = .tuple []

private theorem write_through_cache_spec_denotation (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (seq : SequencePolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S)
    (h : DisjunctionPolicy policy) :
    let I := cacheInterpretation policy invalid seq external
    (cacheSpec.toFormula I ρ).Sat σ ↔ cacheInitialized policy invalid ρ (σ 0) ∧ ∀ n,
      cacheBranchDisjunction I ρ (σ n) (σ (n + 1)) ∨
        cacheObservationIds.map (σ (n + 1)) = cacheObservationIds.map (σ n) := by
  let I := cacheInterpretation policy invalid seq external
  rw [write_through_cache_spec_shape]
  change (cacheInit.toFormula I ρ).Sat σ ∧ (∀ n : Nat, 0 ≤ n →
    cacheNext.toAction I ρ (σ n) (σ (n + 1)) ∨
      cacheObservationIds.map (σ (n + 1)) = cacheObservationIds.map (σ n)) ↔ _
  apply and_congr
  · change (writeThroughCacheInit.toFormula (interpretation policy invalid external) ρ).Sat σ ↔ _
    exact write_through_cache_init_denotation policy invalid external ρ σ
  · simp only [Nat.zero_le, forall_const]
    exact forall_congr' fun _ => or_congr_left (cache_next_branches policy invalid seq external ρ _ _ h)

open Classical NamedFunctions in
private theorem vmem_pair_step (graph : Unspecified.{0}) (memory p request : V) :
    (vmemStep graph (.tuple [p, request])).apply graph memory =
      if request.apply graph (.string "op") = .string "Rd" then memory
      else memory.update graph (request.apply graph (.string "adr"))
        (request.apply graph (.string "val")) := by
  have atTwo : (Value.tuple [p, request]).apply graph (.integer 2) = request :=
    Value.apply_function graph (Graph.lookup_eq_some.mp (Graph.lookup_tuple [p, request] (i := 1) (by simp)))
  simp only [vmemStep, atTwo]
  split <;> rfl

private def QueueEntries (processes addresses values : SetData.{0}) (entries : List V) : Prop :=
  ∀ entry ∈ entries, ∃ p request, processes.mem p ∧ RequestSchema addresses values request ∧
    Value.tuple [p, request] = entry

private theorem vmem_typed (graph : Unspecified.{0}) {processes addresses values : SetData.{0}}
    {memory : V} {entries : List V} (hm : (addresses.functionSet values).mem memory)
    (hq : QueueEntries processes addresses values entries) :
    (addresses.functionSet values).mem (NamedFunctions.vmem graph memory entries) := by
  classical
  induction entries generalizing memory with
  | nil => simpa using hm
  | cons entry entries ih =>
      obtain ⟨p, request, _, typed, rfl⟩ := hq entry List.mem_cons_self
      rw [NamedFunctions.vmem_cons, vmem_pair_step]
      apply ih
      · rcases request_schema_fields graph typed with ⟨read, _⟩ | ⟨write, _, value⟩
        · simpa only [read, ite_true] using hm
        · rw [ite_eq_right (by simp [write, Value.string_injective.eq_iff])]
          exact update_in_function_set _ _ _ _ _ _ hm value
      · exact fun e he => hq e (List.mem_cons_of_mem _ he)

private noncomputable def cacheControlStates : SetData.{0} :=
  .enum [.string "rdy", .string "busy", .string "waiting", .string "done"]

private noncomputable def cacheAbsent (policy : Tagged.Policy) (ρ : RigidEnv V) : V :=
  policy.choice.choose fun v => ¬ v.mem (ρ (interfaceConstant 5))

private noncomputable def cacheLineRange (policy : Tagged.Policy) (ρ : RigidEnv V)
    (values : SetData.{0}) : SetData.{0} :=
  values.union (.enum [cacheAbsent policy ρ])

private def PendingRequests (graph : Unspecified.{0})
    (processes addresses values : SetData.{0}) (control buffer : V) : Prop :=
  ∀ p, processes.mem p →
    (control.apply graph p = .string "busy" ∨ control.apply graph p = .string "waiting") →
      RequestSchema addresses values (buffer.apply graph p)

private def CacheAgrees (graph : Unspecified.{0}) (processes addresses : SetData.{0})
    (absent cache view : V) : Prop :=
  ∀ p a, processes.mem p → addresses.mem a →
    (cache.apply graph p).apply graph a ≠ absent →
    (cache.apply graph p).apply graph a = view.apply graph a

private structure CacheInvariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    (processes addresses values : SetData.{0}) (s : S) : Prop where
  memory : (addresses.functionSet values).mem (s (cacheCoordinate 0))
  control : (processes.functionSet cacheControlStates).mem (s (cacheCoordinate 1))
  buffer : (processes.functionSet (bufferRange policy ρ addresses values)).mem (s (cacheCoordinate 2))
  cache : (processes.functionSet (addresses.functionSet (cacheLineRange policy ρ values))).mem
    (s (cacheCoordinate 3))
  pending : PendingRequests policy.numeric processes addresses values
    (s (cacheCoordinate 1)) (s (cacheCoordinate 2))
  queue : ∃ entries, Value.tuple entries = s (cacheCoordinate 4) ∧
    QueueEntries processes addresses values entries ∧
    CacheAgrees policy.numeric processes addresses (cacheAbsent policy ρ) (s (cacheCoordinate 3))
      (NamedFunctions.vmem policy.numeric (s (cacheCoordinate 0)) entries)

private theorem cache_init_invariant (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (s : S) (processes addresses values : SetData.{0})
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (init : cacheInitialized policy invalid ρ s) :
    CacheInvariant policy ρ processes addresses values s := by
  obtain ⟨⟨mem, ctl, buf, _⟩, cache, queue⟩ := init
  have ctlGraph : s (cacheCoordinate 1) = .function (Graph.ofFn processes fun _ => .string "rdy") := by
    simpa [Tagged.Policy.collectionOperations, proc] using ctl
  have cacheGraph : s (cacheCoordinate 3) =
      .function (Graph.ofFn processes fun _ =>
        .function (Graph.ofFn addresses fun _ => cacheAbsent policy ρ)) := by
    simpa [Tagged.Policy.collectionOperations, proc, adr, cacheAbsent] using cache
  refine ⟨?_, ?_, ?_, ?_, ?_, [], queue.symm, ?_, ?_⟩
  · simpa [Tagged.Policy.collectionOperations, adr, val] using mem
  · rw [ctlGraph]
    exact constant_in_function_set _ _ _ (by simp [cacheControlStates, SetData.mem_enum])
  · rw [buf]
    simp only [Tagged.Policy.collectionOperations, proc, Value.asSet_set]
    exact constant_in_function_set _ _ _ (by simp [bufferRange, SetData.mem_union, SetData.mem_enum])
  · rw [cacheGraph]
    exact constant_in_function_set _ _ _ (constant_in_function_set _ _ _
      (by simp [cacheLineRange, SetData.mem_union, SetData.mem_enum]))
  · intro p hp active
    rw [ctlGraph, Value.apply_function policy.numeric (Graph.relates_ofFn.mpr ⟨hp, rfl⟩)] at active
    simp [Value.string_injective.eq_iff] at active
  · simp [QueueEntries]
  · intro p a hp ha present
    rw [cacheGraph, Value.apply_function policy.numeric (Graph.relates_ofFn.mpr ⟨hp, rfl⟩),
      Value.apply_function policy.numeric (Graph.relates_ofFn.mpr ⟨ha, rfl⟩)] at present
    exact (present rfl).elim

private theorem cache_invariant_coherence (policy : Tagged.Policy) (ρ : RigidEnv V)
    {s : S} {processes addresses values : SetData.{0}}
    (inv : CacheInvariant policy ρ processes addresses values s)
    {p q a : V} (hp : processes.mem p) (hq : processes.mem q) (ha : addresses.mem a)
    (presentP : (Value.apply policy.numeric (s (cacheCoordinate 3)) p).apply policy.numeric a ≠ cacheAbsent policy ρ)
    (presentQ : (Value.apply policy.numeric (s (cacheCoordinate 3)) q).apply policy.numeric a ≠ cacheAbsent policy ρ) :
    (Value.apply policy.numeric (s (cacheCoordinate 3)) p).apply policy.numeric a =
      (Value.apply policy.numeric (s (cacheCoordinate 3)) q).apply policy.numeric a := by
  obtain ⟨_, _, _, agrees⟩ := inv.queue
  exact (agrees p a hp ha presentP).trans (agrees q a hq ha presentQ).symm

private theorem cache_invariant_stutter (policy : Tagged.Policy) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}}
    (inv : CacheInvariant policy ρ processes addresses values s)
    (unchanged : cacheObservationIds.map t = cacheObservationIds.map s) :
    CacheInvariant policy ρ processes addresses values t := by
  simp only [cacheObservationIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at unchanged
  obtain ⟨_, hm, hb, hc, hCache, hQueue⟩ := unchanged
  exact ⟨hm.symm ▸ inv.memory, hc.symm ▸ inv.control, hb.symm ▸ inv.buffer, hCache.symm ▸ inv.cache,
    hc.symm ▸ hb.symm ▸ inv.pending, hm.symm ▸ hCache.symm ▸ hQueue.symm ▸ inv.queue⟩

private theorem pending_after_update (graph : Unspecified.{0})
    {processes addresses values bufferValues : SetData.{0}} {ctl buf p status entry : V}
    (ctlTyped : (processes.functionSet cacheControlStates).mem ctl)
    (bufTyped : (processes.functionSet bufferValues).mem buf) (hp : processes.mem p)
    (previous : PendingRequests graph processes addresses values ctl buf)
    (selected : status = .string "busy" ∨ status = .string "waiting" →
      RequestSchema addresses values entry) :
    PendingRequests graph processes addresses values (ctl.update graph p status) (buf.update graph p entry) := by
  classical
  intro q hq active
  rw [apply_update_of_typed_function graph ctlTyped hp hq] at active
  rw [apply_update_of_typed_function graph bufTyped hp hq]
  by_cases same : q = p
  · rw [ite_eq_left same] at active ⊢
    exact selected active
  · rw [ite_eq_right same] at active ⊢
    exact previous q hq active

private theorem pending_after_control_update (graph : Unspecified.{0})
    {processes addresses values : SetData.{0}} {ctl buf p status : V}
    (ctlTyped : (processes.functionSet cacheControlStates).mem ctl)
    (hp : processes.mem p) (previous : PendingRequests graph processes addresses values ctl buf)
    (selected : status = .string "busy" ∨ status = .string "waiting" →
      RequestSchema addresses values (buf.apply graph p)) :
    PendingRequests graph processes addresses values (ctl.update graph p status) buf := by
  classical
  intro q hq active
  rw [apply_update_of_typed_function graph ctlTyped hp hq] at active
  by_cases same : q = p
  · subst q
    exact selected (by simpa only [ite_true] using active)
  · exact previous q hq (by simpa only [ite_eq_right same] using active)

private theorem buffer_accepts_request (policy : Tagged.Policy) (ρ : RigidEnv V)
    {addresses values : SetData.{0}} {request : V} (typed : RequestSchema addresses values request) :
    (bufferRange policy ρ addresses values).mem request := by
  simp only [bufferRange, SetData.mem_union]
  exact Or.inl (Or.inl typed)

private theorem cache_req_invariant (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {p : V} (hp : processes.mem p)
    (inv : CacheInvariant policy ρ processes addresses values s)
    (step : reqStep cacheCoordinate policy external addresses values s t p)
    (same : Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
      Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)]) :
    CacheInvariant policy ρ processes addresses values t := by
  obtain ⟨_, ⟨request, typed, _, hBuf, hCtl⟩, hMem⟩ := step
  have hc := Value.tuple_injective same
  simp only [List.cons.injEq, and_true] at hc
  refine ⟨hMem.symm ▸ inv.memory, ?_, ?_, hc.1.symm ▸ inv.cache, ?_,
    hMem.symm ▸ hc.1.symm ▸ hc.2.symm ▸ inv.queue⟩
  · rw [hCtl]
    exact update_in_function_set _ _ _ _ _ _ inv.control (by simp [cacheControlStates, SetData.mem_enum])
  · rw [hBuf]
    exact update_in_function_set _ _ _ _ _ _ inv.buffer (buffer_accepts_request policy ρ typed)
  · rw [hCtl, hBuf]
    exact pending_after_update _ inv.control inv.buffer hp inv.pending (fun _ => typed)

private theorem cache_rsp_invariant (policy : Tagged.Policy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {p : V} (hp : processes.mem p)
    (inv : CacheInvariant policy ρ processes addresses values s)
    (step : rspStep cacheCoordinate policy external s t p)
    (same : Value.tuple [t (cacheCoordinate 3), t (cacheCoordinate 4)] =
      Value.tuple [s (cacheCoordinate 3), s (cacheCoordinate 4)]) :
    CacheInvariant policy ρ processes addresses values t := by
  obtain ⟨_, _, hCtl, unchanged⟩ := step
  have hm := Value.tuple_injective unchanged
  have hc := Value.tuple_injective same
  simp only [List.cons.injEq, and_true] at hm hc
  refine ⟨hm.1.symm ▸ inv.memory, ?_, hm.2.symm ▸ inv.buffer, hc.1.symm ▸ inv.cache, ?_,
    hm.1.symm ▸ hc.1.symm ▸ hc.2.symm ▸ inv.queue⟩
  · rw [hCtl]
    exact update_in_function_set _ _ _ _ _ _ inv.control (by simp [cacheControlStates, SetData.mem_enum])
  · rw [hCtl, hm.2]
    exact pending_after_control_update _ inv.control hp inv.pending (by simp [Value.string_injective.eq_iff])

private theorem cache_invariant_control_buffer (policy : Tagged.Policy) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {p status entry : V}
    (hp : processes.mem p) (inv : CacheInvariant policy ρ processes addresses values s)
    (statusTyped : cacheControlStates.mem status)
    (entryTyped : (bufferRange policy ρ addresses values).mem entry)
    (pending : status = .string "busy" ∨ status = .string "waiting" →
      RequestSchema addresses values entry)
    (hCtl : t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p status)
    (hBuf : t (cacheCoordinate 2) = (s (cacheCoordinate 2)).update policy.numeric p entry) :
    (processes.functionSet cacheControlStates).mem (t (cacheCoordinate 1)) ∧
    (processes.functionSet (bufferRange policy ρ addresses values)).mem (t (cacheCoordinate 2)) ∧
    PendingRequests policy.numeric processes addresses values (t (cacheCoordinate 1)) (t (cacheCoordinate 2)) := by
  rw [hCtl, hBuf]
  exact ⟨update_in_function_set _ _ _ _ _ _ inv.control statusTyped,
    update_in_function_set _ _ _ _ _ _ inv.buffer entryTyped,
    pending_after_update _ inv.control inv.buffer hp inv.pending pending⟩

private theorem cache_agrees_update (graph : Unspecified.{0})
    {processes addresses range : SetData.{0}} {cache view absent p a value : V}
    (typed : (processes.functionSet (addresses.functionSet range)).mem cache)
    (hp : processes.mem p) (ha : addresses.mem a) (valueTyped : range.mem value)
    (agrees : CacheAgrees graph processes addresses absent cache view)
    (replacement : value = absent ∨ value = view.apply graph a) :
    let next := cache.updatePath graph [p, a] (fun _ => value)
    (processes.functionSet (addresses.functionSet range)).mem next ∧
      CacheAgrees graph processes addresses absent next view := by
  classical
  change let line := cache.apply graph p
         let next := cache.update graph p (line.update graph a value)
         _
  dsimp only
  have lineTyped := apply_of_typed_function graph typed hp
  refine ⟨update_in_function_set _ _ _ _ _ _ typed
    (update_in_function_set _ _ _ _ _ _ lineTyped valueTyped), ?_⟩
  intro q b hq hb
  simp only [Value.updatePath]
  rw [apply_update_of_typed_function graph typed hp hq]
  by_cases processor : q = p
  · subst q
    rw [ite_eq_left rfl, apply_update_of_typed_function graph lineTyped ha hb]
    by_cases address : b = a
    · subst b
      rw [ite_eq_left rfl]
      exact fun present => replacement.resolve_left present
    · rw [ite_eq_right address]
      exact agrees p b hp hb
  · rw [ite_eq_right processor]
    exact agrees q b hq hb

private theorem cache_memqwr_invariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    {I : Interpretation V CacheSignature .collections} {s t : S}
    {processes addresses values : SetData.{0}} {head : V} {entries : List V}
    (inv : CacheInvariant policy ρ processes addresses values s)
    (hQueue : s (cacheCoordinate 4) = .tuple (head :: entries))
    (step : MemQWrStep I policy.numeric ρ s t)
    (tail : cacheEval I ρ s t cacheWitnesses writeTail = .tuple entries) :
    CacheInvariant policy ρ processes addresses values t := by
  classical
  obtain ⟨old, oldQueue, typed, agrees⟩ := inv.queue
  have oldEq := Value.tuple_injective (oldQueue.trans hQueue)
  subst old
  obtain ⟨p, request, _, requestTyped, rfl⟩ := typed head List.mem_cons_self
  obtain ⟨⟨_, op⟩, hMem, hTail, frame⟩ := step
  have first : (Value.tuple (Value.tuple [p, request] :: entries)).apply policy.numeric (.integer 1) =
      Value.tuple [p, request] :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 0) (by simp)))
  have second : (Value.tuple [p, request]).apply policy.numeric (.integer 2) = request :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 1) (by simp)))
  simp only [queueField, queueEntry, hQueue, first, second] at op hMem
  rcases request_schema_fields policy.numeric requestTyped with ⟨read, _⟩ | ⟨_, _, valueTyped⟩
  · simp [read, Value.string_injective.eq_iff] at op
  have frameEq := Value.tuple_injective frame
  simp only [writeFrameIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at frameEq
  obtain ⟨_, hBuf, hCtl, hCache⟩ := frameEq
  rw [NamedFunctions.vmem_cons, vmem_pair_step, ite_eq_right (by simp [op, Value.string_injective.eq_iff])] at agrees
  refine ⟨?_, hCtl.symm ▸ inv.control, hBuf.symm ▸ inv.buffer, hCache.symm ▸ inv.cache,
    hCtl.symm ▸ hBuf.symm ▸ inv.pending, entries, (hTail.trans tail).symm, ?_, ?_⟩
  · rw [hMem]
    exact update_in_function_set _ _ _ _ _ _ inv.memory valueTyped
  · exact fun e he => typed e (List.mem_cons_of_mem _ he)
  · simpa only [hMem, hCache] using agrees

private theorem cache_memqrd_invariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    {I : Interpretation V CacheSignature .collections} {s t : S}
    {processes addresses values : SetData.{0}} {head : V} {entries : List V}
    (inv : CacheInvariant policy ρ processes addresses values s)
    (hQueue : s (cacheCoordinate 4) = .tuple (head :: entries))
    (step : MemQRdStep I policy.numeric ρ s t (head :: entries))
    (tail : cacheEval I ρ s t cacheWitnesses readTail = .tuple entries) :
    CacheInvariant policy ρ processes addresses values t := by
  classical
  obtain ⟨old, oldQueue, typed, agrees⟩ := inv.queue
  have oldEq := Value.tuple_injective (oldQueue.trans hQueue)
  subst old
  obtain ⟨p, request, hp, requestTyped, rfl⟩ := typed head List.mem_cons_self
  obtain ⟨⟨_, op⟩, hTail, hCache, frame⟩ := step
  have first : (Value.tuple (Value.tuple [p, request] :: entries)).apply policy.numeric (.integer 1) =
      Value.tuple [p, request] :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 0) (by simp)))
  have atOne : (Value.tuple [p, request]).apply policy.numeric (.integer 1) = p :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 0) (by simp)))
  have atTwo : (Value.tuple [p, request]).apply policy.numeric (.integer 2) = request :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 1) (by simp)))
  simp only [queueField, queueEntry, hQueue, first, atTwo] at op
  simp only [queueField, queueEntry, hQueue, first, atOne, atTwo] at hCache
  have ha : addresses.mem (request.apply policy.numeric (.string "adr")) := by
    rcases request_schema_fields policy.numeric requestTyped with ⟨_, ha⟩ | ⟨_, ha, _⟩ <;> exact ha
  have frameEq := Value.tuple_injective frame
  simp only [readFrameIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at frameEq
  obtain ⟨_, hMem, hBuf, hCtl⟩ := frameEq
  let view := NamedFunctions.vmem policy.numeric (s (cacheCoordinate 0)) entries
  have hView : NamedFunctions.vmem policy.numeric (s (cacheCoordinate 0))
      (Value.tuple [p, request] :: entries) = view := by
    rw [NamedFunctions.vmem_cons, vmem_pair_step, ite_eq_left op]
  rw [hView] at hCache agrees
  have remaining : QueueEntries processes addresses values entries :=
    fun e he => typed e (List.mem_cons_of_mem _ he)
  have valueTyped : (cacheLineRange policy ρ values).mem
      (view.apply policy.numeric (request.apply policy.numeric (.string "adr"))) :=
    SetData.mem_union.mpr (Or.inl (apply_of_typed_function _ (vmem_typed _ inv.memory remaining) ha))
  obtain ⟨cacheTyped, agreesNext⟩ :=
    cache_agrees_update policy.numeric inv.cache hp ha valueTyped agrees (Or.inr rfl)
  exact ⟨hMem.symm ▸ inv.memory, hCtl.symm ▸ inv.control, hBuf.symm ▸ inv.buffer,
    hCache.symm ▸ cacheTyped, hCtl.symm ▸ hBuf.symm ▸ inv.pending,
    entries, (hTail.trans tail).symm, remaining, hMem.symm ▸ hCache.symm ▸ agreesNext⟩

private theorem request_address_typed (graph : Unspecified.{0}) {addresses values : SetData.{0}}
    {request : V} (typed : RequestSchema addresses values request) :
    addresses.mem (request.apply graph (.string "adr")) := by
  rcases request_schema_fields graph typed with ⟨_, ha⟩ | ⟨_, ha, _⟩ <;> exact ha

private theorem cache_dord_invariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {p : V}
    (hp : processes.mem p) (inv : CacheInvariant policy ρ processes addresses values s)
    (active : (s (cacheCoordinate 1)).apply policy.numeric p = .string "busy" ∨
      (s (cacheCoordinate 1)).apply policy.numeric p = .string "waiting")
    (present : let a := ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "adr")
      ((s (cacheCoordinate 3)).apply policy.numeric p).apply policy.numeric a ≠ cacheAbsent policy ρ)
    (hBuf : t (cacheCoordinate 2) = (s (cacheCoordinate 2)).update policy.numeric p
      (((s (cacheCoordinate 3)).apply policy.numeric p).apply policy.numeric
        (((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "adr"))))
    (hCtl : t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p (.string "done"))
    (frame : Value.tuple ([memInt, cacheCoordinate 0, cacheCoordinate 3, cacheCoordinate 4].map t) =
      Value.tuple ([memInt, cacheCoordinate 0, cacheCoordinate 3, cacheCoordinate 4].map s)) :
    CacheInvariant policy ρ processes addresses values t := by
  let a := ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "adr")
  let hit := ((s (cacheCoordinate 3)).apply policy.numeric p).apply policy.numeric a
  have ha := request_address_typed policy.numeric (inv.pending p hp active)
  have hitTyped : (cacheLineRange policy ρ values).mem hit :=
    apply_of_typed_function _ (apply_of_typed_function _ inv.cache hp) ha
  have valueTyped : values.mem hit := (SetData.mem_union.mp hitTyped).resolve_right fun h => present
    (by simpa [SetData.mem_enum] using h)
  have responseTyped : (bufferRange policy ρ addresses values).mem hit := by
    simp only [bufferRange, SetData.mem_union]
    exact Or.inl (Or.inr valueTyped)
  obtain ⟨ctl, buf, pending⟩ := cache_invariant_control_buffer policy ρ hp inv
    (by simp [cacheControlStates, SetData.mem_enum]) responseTyped
    (by simp [Value.string_injective.eq_iff]) hCtl hBuf
  have same := Value.tuple_injective frame
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  obtain ⟨_, hMem, hCache, hQueue⟩ := same
  exact ⟨hMem.symm ▸ inv.memory, ctl, buf, hCache.symm ▸ inv.cache, pending,
    hMem.symm ▸ hCache.symm ▸ hQueue.symm ▸ inv.queue⟩

private theorem cache_evict_invariant (policy : Tagged.Policy) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {p a : V}
    (hp : processes.mem p) (ha : addresses.mem a)
    (inv : CacheInvariant policy ρ processes addresses values s)
    (hCache : t (cacheCoordinate 3) = (s (cacheCoordinate 3)).updatePath policy.numeric [p, a]
      (fun _ => cacheAbsent policy ρ))
    (frame : Value.tuple ([memInt, cacheCoordinate 0, cacheCoordinate 2, cacheCoordinate 1,
      cacheCoordinate 4].map t) =
      Value.tuple ([memInt, cacheCoordinate 0, cacheCoordinate 2, cacheCoordinate 1, cacheCoordinate 4].map s)) :
    CacheInvariant policy ρ processes addresses values t := by
  obtain ⟨entries, hQueue, typed, agrees⟩ := inv.queue
  have valueTyped : (cacheLineRange policy ρ values).mem (cacheAbsent policy ρ) := by
    simp [cacheLineRange, SetData.mem_union, SetData.mem_enum]
  obtain ⟨cache, nextAgrees⟩ :=
    cache_agrees_update _ inv.cache hp ha valueTyped agrees (Or.inl rfl)
  have same := Value.tuple_injective frame
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  obtain ⟨_, hMem, hBuf, hCtl, hTail⟩ := same
  exact ⟨hMem.symm ▸ inv.memory, hCtl.symm ▸ inv.control, hBuf.symm ▸ inv.buffer, hCache.symm ▸ cache,
    hCtl.symm ▸ hBuf.symm ▸ inv.pending, entries, hQueue.trans hTail.symm, typed,
    hCache.symm ▸ hMem.symm ▸ nextAgrees⟩

private noncomputable def processorControl : CacheTerm :=
  .index rfl (.flexible (cacheCoordinate 1)) (.witness 0)

private noncomputable def processorAddress : CacheTerm :=
  .index rfl (.index rfl (.flexible (cacheCoordinate 2)) (.witness 0)) (.string rfl "adr")

private noncomputable def processorHit : CacheTerm :=
  .index rfl (.index rfl (.flexible (cacheCoordinate 3)) (.witness 0)) processorAddress

private noncomputable def cacheAbsentTerm (slot : Nat) : CacheTerm :=
  .choose slot none (.mem true (.witness slot) (.rigid (interfaceConstant 5)))

private noncomputable def cacheAssign (unit operand coordinate : Nat) (rhs : CacheTerm) : CacheTerm :=
  .eq false (.prime ⟨"WriteThroughCache", [.unit unit, .body, .operand operand, .operand 0]⟩
    (.flexible (cacheCoordinate coordinate))) rhs

private noncomputable def readHitFrame : List BindingId :=
  [memInt, cacheCoordinate 0, cacheCoordinate 3, cacheCoordinate 4]

private noncomputable def evictFrame : List BindingId :=
  [memInt, cacheCoordinate 0, cacheCoordinate 2, cacheCoordinate 1, cacheCoordinate 4]

private theorem cache_dord_shape :
    cacheBranches.doRd = .junction .conjunction [
      .mem false processorControl (.enum [.string rfl "busy", .string rfl "waiting"]),
      .eq false (.index rfl (.index rfl (.flexible (cacheCoordinate 2)) (.witness 0)) (.string rfl "op"))
        (.string rfl "Rd"),
      .eq true processorHit (cacheAbsentTerm 13),
      cacheAssign 10 3 2 (.except rfl (.flexible (cacheCoordinate 2)) [(14, [.witness 0], processorHit)]),
      cacheAssign 10 4 1 (.except rfl (.flexible (cacheCoordinate 1)) [(15, [.witness 0], .string rfl "done")]),
      queueFrame ⟨"WriteThroughCache", [.unit 10, .body, .operand 5]⟩ readHitFrame] := rfl

private theorem cache_evict_shape :
    cacheBranches.evict = .junction .conjunction [
      .logic .implies (.eq false processorControl (.string rfl "waiting"))
        (.eq true processorAddress (.witness 28)),
      cacheAssign 15 1 3 (.except rfl (.flexible (cacheCoordinate 3))
        [(29, [.witness 0, .witness 28], cacheAbsentTerm 30)]),
      queueFrame ⟨"WriteThroughCache", [.unit 15, .body, .operand 2]⟩ evictFrame] := rfl

private theorem cache_absent_eval (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (s t : S) (w : Nat → V) (slot : Nat) :
    cacheEval (cacheInterpretation policy invalid seq external) ρ s t w (cacheAbsentTerm slot) =
      cacheAbsent policy ρ := by
  change policy.choice.choose _ = policy.choice.choose _
  apply Data.ChoicePolicy.congr
  intro v
  change policy.booleans.holds (policy.booleans.ofProp
    (¬ (withWitness w slot v slot).mem (ρ (interfaceConstant 5)))) ↔ _
  simp [withWitness, Booleans.holds_ofProp]

private theorem implies_ofProp (B : Booleans V) (p q : Prop) :
    Logic.implies.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (p → q) := by
  classical
  have distinct : B.falseValue ≠ B.trueValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq, distinct, Ne.symm distinct, B.not_holds_false, B.holds_true]

private theorem cache_dord_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (s t : S) (p : V) :
    let read := Value.apply policy.numeric
    let ctl := read (s (cacheCoordinate 1)) p
    let request := read (s (cacheCoordinate 2)) p
    let hit := read (read (s (cacheCoordinate 3)) p) (read request (.string "adr"))
    (cacheEval (cacheInterpretation policy invalid seq external) ρ s t
      (withWitness cacheWitnesses 0 p) cacheBranches.doRd).isTrue ↔
      (ctl = .string "busy" ∨ ctl = .string "waiting") ∧
      read request (.string "op") = .string "Rd" ∧ hit ≠ cacheAbsent policy ρ ∧
      t (cacheCoordinate 2) = (s (cacheCoordinate 2)).update policy.numeric p hit ∧
      t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p (.string "done") ∧
      Value.tuple (readHitFrame.map t) = Value.tuple (readHitFrame.map s) := by
  classical
  rw [cache_dord_shape]
  change policy.booleans.holds (cacheEval _ ρ s t _ _) ↔ _
  simp only [cacheEval, cacheInterpretation]
  rw [eval_conjunction]
  all_goals
    simp [Term.evalList, Term.eval, processorControl, processorHit, processorAddress,
      cacheAssign, queueFrame, Term.evalClauses, Booleans.isBoolean_ofProp, Booleans.holds_ofProp]
  change (Value.mem _ (Value.set (SetData.enum _)) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  have absent (w : Nat → V) := cache_absent_eval policy invalid seq external ρ s t w 13
  simp only [cacheEval, cacheInterpretation] at absent
  rw [absent]
  simp [Value.mem_set, SetData.mem_enum, withWitness, readHitFrame, Term.evalList, Term.eval,
    Operations.collection, Tagged.Policy.collectionOperations, Tagged.Policy.operations,
    Value.updateClauses, Value.updatePath_single]

private theorem cache_evict_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (s t : S) (p a : V) :
    let read := Value.apply policy.numeric
    (cacheEval (cacheInterpretation policy invalid seq external) ρ s t
      (withWitness (withWitness cacheWitnesses 0 p) 28 a) cacheBranches.evict).isTrue ↔
      (read (s (cacheCoordinate 1)) p = .string "waiting" →
        read (read (s (cacheCoordinate 2)) p) (.string "adr") ≠ a) ∧
      t (cacheCoordinate 3) = (s (cacheCoordinate 3)).updatePath policy.numeric [p, a]
        (fun _ => cacheAbsent policy ρ) ∧
      Value.tuple (evictFrame.map t) = Value.tuple (evictFrame.map s) := by
  classical
  rw [cache_evict_shape]
  change policy.booleans.holds (cacheEval _ ρ s t _ _) ↔ _
  simp only [cacheEval, cacheInterpretation]
  rw [eval_conjunction]
  · have absent (w : Nat → V) := cache_absent_eval policy invalid seq external ρ s t w 30
    simp only [cacheEval, cacheInterpretation] at absent
    simp [Term.evalList, Term.eval, processorControl, processorAddress, cacheAssign,
      queueFrame, Term.evalClauses, implies_ofProp, Booleans.holds_ofProp, absent,
      withWitness, evictFrame]
    rfl
  · simp [Term.evalList, Term.eval, cacheAssign, queueFrame, implies_ofProp, Booleans.isBoolean_ofProp]

private theorem queue_entries_snoc {processes addresses values : SetData.{0}} {entries : List V}
    (typed : QueueEntries processes addresses values entries) {p request : V}
    (hp : processes.mem p) (hr : RequestSchema addresses values request) :
    QueueEntries processes addresses values (entries ++ [Value.tuple [p, request]]) := by
  intro e he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with inQueue | rfl
  · exact typed e inQueue
  · exact ⟨p, request, hp, hr, rfl⟩

private theorem cache_rdmiss_invariant (policy : Tagged.Policy) (seq : SequencePolicy)
    (ρ : RigidEnv V) {s t : S} {processes addresses values : SetData.{0}} {p : V}
    {entries : List V} {limit : Int} (hp : processes.mem p)
    (inv : CacheInvariant policy ρ processes addresses values s)
    (queue : s (cacheCoordinate 4) = .tuple entries)
    (step : WriteThroughCache.rdMissStep policy seq ρ s t p entries limit) :
    CacheInvariant policy ρ processes addresses values t := by
  classical
  obtain ⟨old, oldQueue, typed, agrees⟩ := inv.queue
  have oldEq := Value.tuple_injective (oldQueue.trans queue)
  subst old
  unfold WriteThroughCache.rdMissStep at step
  obtain ⟨busy, read, _, _, hQueue, hCtl, _, hMem, hBuf, hCache⟩ := step
  change t (cacheCoordinate 0) = s (cacheCoordinate 0) at hMem
  change t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p (.string "waiting") at hCtl
  change t (cacheCoordinate 2) = s (cacheCoordinate 2) at hBuf
  change t (cacheCoordinate 3) = s (cacheCoordinate 3) at hCache
  let request := (s (cacheCoordinate 2)).apply policy.numeric p
  have hr : RequestSchema addresses values request := inv.pending p hp (Or.inl busy)
  change t (cacheCoordinate 4) = (s (cacheCoordinate 4)).append seq (.tuple [p, request]) at hQueue
  rw [queue, Value.append_tuple] at hQueue
  let appended : List V := entries ++ [Value.tuple [p, request]]
  have appendedQueue : Value.tuple appended = t (cacheCoordinate 4) := hQueue.symm
  have appendedTyped : QueueEntries processes addresses values appended := queue_entries_snoc typed hp hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hMem] using inv.memory
  · rw [hCtl]
    exact update_in_function_set _ _ _ _ _ _ inv.control (by simp [cacheControlStates, SetData.mem_enum])
  · simpa only [hBuf] using inv.buffer
  · simpa only [hCache] using inv.cache
  · rw [hCtl, hBuf]
    exact pending_after_control_update _ inv.control hp inv.pending (fun _ => hr)
  · refine Exists.intro appended ⟨appendedQueue, appendedTyped, ?_⟩
    change CacheAgrees policy.numeric processes addresses (cacheAbsent policy ρ) (t (cacheCoordinate 3))
      (NamedFunctions.vmem policy.numeric (t (cacheCoordinate 0)) (entries ++ [Value.tuple [p, request]]))
    change request.apply policy.numeric (.string "op") = .string "Rd" at read
    rw [hMem, hCache, NamedFunctions.vmem_snoc, vmem_pair_step, ite_eq_left read]
    exact agrees

open Classical in
private theorem cache_write_invariant (graph : Unspecified.{0})
    {processes addresses range viewRange : SetData.{0}} {cache view absent p a value : V}
    (typed : (processes.functionSet (addresses.functionSet range)).mem cache)
    (viewTyped : (addresses.functionSet viewRange).mem view)
    (ha : addresses.mem a) (valueTyped : range.mem value)
    (agrees : CacheAgrees graph processes addresses absent cache view) :
    let line := fun q => cache.apply graph q
    let nextLine := fun q =>
      if p = q ∨ (line q).apply graph a ≠ absent then (line q).update graph a value else line q
    let next := Value.function (Graph.ofFn processes nextLine)
    (processes.functionSet (addresses.functionSet range)).mem next ∧
      CacheAgrees graph processes addresses absent next (view.update graph a value) := by
  dsimp only
  refine ⟨SetData.mem_functionSet.mpr ⟨_, rfl, Graph.domain_ofFn _ _, ?_⟩, ?_⟩
  · intro q x rel
    obtain ⟨hq, rfl⟩ := Graph.relates_ofFn.mp rel
    have lineTyped := apply_of_typed_function graph typed hq
    split
    · exact update_in_function_set _ _ _ _ _ _ lineTyped valueTyped
    · exact lineTyped
  · intro q b hq hb
    rw [Value.apply_function graph (Graph.relates_ofFn.mpr ⟨hq, rfl⟩),
      apply_update_of_typed_function graph viewTyped ha hb]
    have lineTyped := apply_of_typed_function graph typed hq
    by_cases update : p = q ∨ (cache.apply graph q).apply graph a ≠ absent
    · rw [ite_eq_left update, apply_update_of_typed_function graph lineTyped ha hb]
      by_cases same : b = a
      · simp only [ite_eq_left same, eq_self, implies_true]
      · simp only [ite_eq_right same]
        exact agrees q b hq hb
    · rw [ite_eq_right update]
      by_cases same : b = a
      · subst b
        exact fun present => (update (Or.inr present)).elim
      · simp only [ite_eq_right same]
        exact agrees q b hq hb

private theorem cache_dowr_invariant (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (ρ : RigidEnv V) {s t : S} {processes addresses values : SetData.{0}}
    {p : V} {entries : List V} {limit : Int} (hp : processes.mem p)
    (proc : ρ (interfaceConstant 3) = .set processes)
    (inv : CacheInvariant policy ρ processes addresses values s)
    (queue : s (cacheCoordinate 4) = .tuple entries)
    (step : WriteThroughCache.doWrStep policy invalid seq ρ s t p entries limit) :
    CacheInvariant policy ρ processes addresses values t := by
  classical
  obtain ⟨old, oldQueue, typed, agrees⟩ := inv.queue
  have oldEq := Value.tuple_injective (oldQueue.trans queue)
  subst old
  unfold WriteThroughCache.doWrStep at step
  obtain ⟨busy, write, _, hCache, hQueue, hBuf, hCtl, _, hMem⟩ := step
  change t (cacheCoordinate 0) = s (cacheCoordinate 0) at hMem
  let request := (s (cacheCoordinate 2)).apply policy.numeric p
  have hr : RequestSchema addresses values request := inv.pending p hp (Or.inl busy)
  have fields := request_schema_fields policy.numeric hr
  rcases fields with ⟨read, _⟩ | ⟨_, ha, hv⟩
  · change request.apply policy.numeric (.string "op") = .string "Wr" at write
    simp [write, Value.string_injective.eq_iff] at read
  have viewTyped := vmem_typed policy.numeric inv.memory typed
  have valueTyped : (cacheLineRange policy ρ values).mem (request.apply policy.numeric (.string "val")) :=
    SetData.mem_union.mpr (Or.inl hv)
  obtain ⟨nextCache, nextAgrees⟩ := cache_write_invariant policy.numeric inv.cache viewTyped ha valueTyped agrees
    (p := p)
  have hCache' : t (cacheCoordinate 3) = _ := hCache
  change t (cacheCoordinate 3) = WriteThroughCache.writeCache policy invalid ρ s p request at hCache'
  simp only [WriteThroughCache.writeCache, show ρ WriteThroughCache.proc = .set processes from proc,
    Tagged.Policy.collectionOperations, Value.asSet_set] at hCache'
  have absentTyped : (bufferRange policy ρ addresses values).mem (WriteThroughCache.noVal policy ρ) := by
    unfold bufferRange
    apply SetData.mem_union.mpr
    right
    change (SetData.enum [WriteThroughCache.noVal policy ρ]).mem (WriteThroughCache.noVal policy ρ)
    simp [SetData.mem_enum]
  obtain ⟨ctl, buffer, pending⟩ := cache_invariant_control_buffer policy ρ hp inv
    (by simp [cacheControlStates, SetData.mem_enum]) absentTyped
    (by simp [Value.string_injective.eq_iff]) hCtl hBuf
  change t (cacheCoordinate 4) = (s (cacheCoordinate 4)).append seq (.tuple [p, request]) at hQueue
  rw [queue, Value.append_tuple] at hQueue
  let appended : List V := entries ++ [Value.tuple [p, request]]
  have appendedQueue : Value.tuple appended = t (cacheCoordinate 4) := hQueue.symm
  have appendedTyped : QueueEntries processes addresses values appended := queue_entries_snoc typed hp hr
  refine ⟨?_, ctl, buffer, ?_, pending, ?_⟩
  · simpa only [hMem] using inv.memory
  · rw [hCache']
    exact nextCache
  · refine Exists.intro appended ⟨appendedQueue, appendedTyped, ?_⟩
    change CacheAgrees policy.numeric processes addresses (cacheAbsent policy ρ) (t (cacheCoordinate 3))
      (NamedFunctions.vmem policy.numeric (t (cacheCoordinate 0)) (entries ++ [Value.tuple [p, request]]))
    rw [hCache', hMem, NamedFunctions.vmem_snoc, vmem_pair_step]
    change request.apply policy.numeric (.string "op") = .string "Wr" at write
    rw [ite_eq_right (by simp [write, Value.string_injective.eq_iff])]
    exact nextAgrees

private noncomputable def cacheTailBound (slot : Nat) : WriteThroughCache.SourceTerm :=
  WriteThroughCache.interval (.numeral 1)
    (WriteThroughCache.numeric 2 .sub NamedFunctions.Source.parsedSub
      [WriteThroughCache.lengthTerm slot (.flexible WriteThroughCache.memQ), .numeral 1])

private noncomputable def cacheTailIndex (slot : Nat) : WriteThroughCache.SourceTerm :=
  WriteThroughCache.numeric 1 .add (by
    simp [Sequences.parsedOperatorAt, Sequences.parsedLenId, Sequences.parsedNumericAt,
      Sequences.naturalsId, Sequences.sequencesId, Sequences.revision, List.lookup])
    [.witness (slot + 1), .numeral 1]

private noncomputable def cacheTailTerm (slot : Nat) : WriteThroughCache.SourceTerm :=
  let source : Site := ⟨Sequences.sequencesId, [.unit 6, .body, .arm 0, .operand 1]⟩
  let queue : WriteThroughCache.SourceTerm := .flexible WriteThroughCache.memQ
  .cases [(.eq true queue (.tuple rfl []),
    .function rfl source (.declared (source.child (.bound 0) |>.child (.binder 0))) (slot + 1)
      (cacheTailBound slot) (.index rfl queue (cacheTailIndex slot)))] none

private theorem cache_tail_shapes : readTail = cacheTailTerm 0 ∧ writeTail = cacheTailTerm 1 :=
  ⟨rfl, rfl⟩

private theorem cache_tail_graph (graph : Unspecified.{0}) (head : V) (entries : List V) :
    Graph.ofFn (.intRange 1 entries.length)
      (fun key => (Value.tuple (head :: entries)).apply graph (Value.add graph key (.integer 1))) =
      Graph.tuple entries := by
  apply Graph.ext_of_domain_lookup (by simp)
  intro key hKey
  rw [Graph.domain_ofFn] at hKey
  obtain ⟨j, rfl, lo, hi⟩ := (SetData.mem_intRange 1 entries.length).mp hKey
  let i := (j - 1).toNat
  have hi' : i < entries.length := by omega
  have hNext : i + 1 < (head :: entries).length := by simpa using hi'
  have tailKey : (↑(i + 1) : Int) = j := by omega
  have headKey : j + 1 = (↑(i + 1 + 1) : Int) := by omega
  rw [Graph.lookup_ofFn hKey, Value.add_integer, headKey, ← tailKey, Graph.lookup_tuple _ hi']
  congr 1
  exact Value.apply_function graph (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ hNext))

private theorem cache_tail_agrees (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V WriteThroughCache.interfaceSignature)
    (ρ : RigidEnv V) (s t : S) (slot : Nat) (head : V) (entries : List V)
    (queue : s (cacheCoordinate 4) = .tuple (head :: entries)) :
    WriteThroughCache.eval policy invalid seq external ρ s t cacheWitnesses (cacheTailTerm slot) =
      .tuple entries := by
  let eval := WriteThroughCache.eval policy invalid seq external ρ s t
  have length := WriteThroughCache.length_agrees policy invalid seq external ρ s t
    cacheWitnesses slot (head :: entries) queue
  rw [show s WriteThroughCache.memQ = .tuple (head :: entries) from queue, Value.len_tuple] at length
  have nonempty : s (cacheCoordinate 4) ≠ .tuple [] := fun h =>
    List.cons_ne_nil head entries (Value.tuple_injective (queue.symm.trans h))
  have one (w : Nat → V) :
      WriteThroughCache.eval policy invalid seq external ρ s t w (.numeral 1) = .integer 1 := rfl
  have bound : eval cacheWitnesses (cacheTailBound slot) = .set (.intRange 1 entries.length) := by
    unfold eval cacheTailBound WriteThroughCache.interval
    rw [WriteThroughCache.eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply, one]
    rw [WriteThroughCache.eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.sub_apply, one]
    have size : ((head :: entries).length : Int) - 1 = (entries.length : Int) := by simp
    rw [length, Value.sub_integer, size, Value.interval_integer]
  have index (key : V) : eval (withWitness cacheWitnesses (slot + 1) key) (cacheTailIndex slot) =
      Value.add policy.numeric key (.integer 1) := by
    unfold eval cacheTailIndex
    rw [WriteThroughCache.eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply, one]
    change Value.add policy.numeric (withWitness cacheWitnesses (slot + 1) key (slot + 1)) (.integer 1) = _
    rw [withWitness, ite_eq_left rfl]
  change policy.booleans.evalCase policy.choice
    [(policy.booleans.ofProp (s (cacheCoordinate 4) ≠ .tuple []),
      (policy.collectionOperations invalid).function (eval cacheWitnesses (cacheTailBound slot))
        (fun key => (s (cacheCoordinate 4)).apply policy.numeric
          (eval (withWitness cacheWitnesses (slot + 1) key) (cacheTailIndex slot))))] none = _
  rw [show policy.booleans.ofProp (s (cacheCoordinate 4) ≠ .tuple []) = policy.booleans.trueValue by
    rw [Booleans.ofProp, ite_eq_left nonempty], Booleans.evalCase_single_true, bound]
  simp only [index, queue, Tagged.Policy.collectionOperations, Value.asSet_set]
  exact congrArg Value.function (cache_tail_graph policy.numeric head entries)

private theorem cache_enqueue_shapes :
    cacheBranches.rdMiss = WriteThroughCache.rdMissTerm ∧
    cacheBranches.doWr = WriteThroughCache.doWrTerm :=
  ⟨rfl, rfl⟩

private theorem cache_next_invariant (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {limit : Int}
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (inv : CacheInvariant policy ρ processes addresses values s)
    (step : cacheBranchDisjunction (cacheInterpretation policy invalid seq external) ρ s t) :
    CacheInvariant policy ρ processes addresses values t := by
  obtain ⟨entries, queue, _, _⟩ := inv.queue
  let I := cacheInterpretation policy invalid seq external
  change cacheBranchDisjunction I ρ s t at step
  rcases step with ⟨p, hp, req | rsp | miss | hit | write | ⟨a, ha, evict⟩⟩ | commit | fill
  · obtain ⟨req, frame⟩ :=
      (cache_req_endpoints policy invalid seq external ρ s t p addresses values adr val sendBoolean).mp req
    exact cache_req_invariant policy external ρ (by simpa only [proc, Value.mem_set] using hp) inv req frame
  · obtain ⟨rsp, frame⟩ := (cache_rsp_endpoints policy invalid seq external ρ s t p replyBoolean).mp rsp
    exact cache_rsp_invariant policy external ρ (by simpa only [proc, Value.mem_set] using hp) inv rsp frame
  · rw [cache_enqueue_shapes.1] at miss
    have normalized := (WriteThroughCache.rdMiss_denotation policy invalid seq external ρ s t
      cacheWitnesses p entries limit queue.symm capacity).mp miss
    exact cache_rdmiss_invariant policy seq ρ (by simpa only [proc, Value.mem_set] using hp)
      inv queue.symm normalized
  · obtain ⟨active, _, present, hBuf, hCtl, frame⟩ :=
      (cache_dord_endpoints policy invalid seq external ρ s t p).mp hit
    exact cache_dord_invariant policy ρ (by simpa only [proc, Value.mem_set] using hp)
      inv active present hBuf hCtl frame
  · rw [cache_enqueue_shapes.2] at write
    have normalized := (WriteThroughCache.doWr_denotation policy invalid seq external ρ s t
      cacheWitnesses p entries limit queue.symm capacity).mp write
    exact cache_dowr_invariant policy invalid seq ρ (by simpa only [proc, Value.mem_set] using hp)
      proc inv queue.symm normalized
  · obtain ⟨_, hCache, frame⟩ := (cache_evict_endpoints policy invalid seq external ρ s t p a).mp evict
    exact cache_evict_invariant policy ρ (by simpa only [proc, Value.mem_set] using hp)
      (by simpa only [adr, Value.mem_set] using ha) inv hCache frame
  · have normalized := (cache_memqwr_endpoints policy invalid seq external ρ s t).mp commit
    cases entries with
    | nil => exact (normalized.1.1 queue.symm).elim
    | cons head tail =>
        exact cache_memqwr_invariant policy ρ inv queue.symm normalized
          (cache_tail_shapes.2 ▸ cache_tail_agrees policy invalid seq external ρ s t 1 head tail queue.symm)
  · have normalized := (cache_memqrd_endpoints policy invalid seq external ρ s t entries queue.symm).mp fill
    cases entries with
    | nil => exact (normalized.1.1 queue.symm).elim
    | cons head tail =>
        exact cache_memqrd_invariant policy ρ inv queue.symm normalized
          (cache_tail_shapes.1 ▸ cache_tail_agrees policy invalid seq external ρ s t 0 head tail queue.symm)

/-- Exact source Spec implies the strengthened tagged invariant at every state. -/
private theorem write_through_cache_invariant (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (σ : Behavior S) (processes addresses values : SetData.{0}) (limit : Int)
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (disjunction : DisjunctionPolicy policy)
    (spec : (cacheSpec.toFormula (cacheInterpretation policy invalid seq external) ρ).Sat σ) :
    ∀ n, CacheInvariant policy ρ processes addresses values (σ n) := by
  obtain ⟨initial, next⟩ :=
    (write_through_cache_spec_denotation policy invalid seq external ρ σ disjunction).mp spec
  intro n
  induction n with
  | zero => exact cache_init_invariant policy invalid ρ (σ 0) processes addresses values proc adr val initial
  | succ n ih =>
      rcases next n with step | stutter
      · exact cache_next_invariant policy invalid seq external ρ proc adr val capacity
          sendBoolean replyBoolean ih step
      · exact cache_invariant_stutter policy ρ ih stutter

/-- The first root theorem at unit 18 of the pinned WriteThroughCache graph. -/
private theorem write_through_cache_safety (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (σ : Behavior S) (processes addresses values : SetData.{0}) (limit : Nat)
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (_capacityPositive : 0 < limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (disjunction : DisjunctionPolicy policy) :
    ((cacheSpec.toFormula (cacheInterpretation policy invalid seq external) ρ).imp
      (.always (.state fun s =>
        CachePredicates.HoldsTypeInvariant policy invalid seq ⟨ρ, s⟩ ∧
        CachePredicates.HoldsCoherence policy invalid seq ⟨ρ, s⟩))).Sat σ := by
  change Formula.Holds σ (Formula.imp _ _) 0
  rw [Formula.holds_imp]
  intro spec n _
  have inv := write_through_cache_invariant policy invalid seq external ρ σ processes addresses values limit
    proc adr val capacity sendBoolean replyBoolean disjunction spec n
  change CachePredicates.HoldsTypeInvariant policy invalid seq ⟨ρ, σ n⟩ ∧
    CachePredicates.HoldsCoherence policy invalid seq ⟨ρ, σ n⟩
  have absent : CachePredicates.absent policy values = cacheAbsent policy ρ := by
    simp only [CachePredicates.absent, cacheAbsent, val, Value.mem_set]
  constructor
  · apply (CachePredicates.typeInvariant_denotation policy invalid seq ⟨ρ, σ n⟩ proc adr val).mpr
    obtain ⟨entries, queue, typed, _⟩ := inv.queue
    refine ⟨inv.memory, inv.control, ?_, ?_, entries, queue, ?_⟩
    · rw [absent]
      exact inv.buffer
    · rw [CachePredicates.withAbsent, absent]
      exact inv.cache
    · intro entry he
      obtain ⟨p, request, hp, hr, eq⟩ := typed entry he
      exact ⟨p, request, hp, SetData.mem_union.mpr hr, eq⟩
  · apply (CachePredicates.coherence_denotation policy invalid seq ⟨ρ, σ n⟩ proc adr val).mpr
    intro p q a hp hq ha presentP presentQ
    rw [absent] at presentP presentQ
    exact cache_invariant_coherence policy ρ inv hp hq ha (Ne.symm presentP) (Ne.symm presentQ)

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
    ``Tagged.Policy.setUnion_set, ``Tagged.Policy.setUnion_of_asSet_none,
    ``lowerActionWithPredecessor, ``lowerFormulaWithPredecessor, ``write_through_cache_next_shape,
    ``write_through_cache_spec_shape, ``cache_predecessor_scope_shape, ``cache_predecessor_scope_denotation,
    ``cache_memq_shapes, ``cache_tail_origins, ``write_through_cache_next_endpoints, ``write_through_cache_spec_denotation,
    ``NamedFunctions.vmem_eq_foldl, ``NamedFunctions.vmem_nil, ``NamedFunctions.vmem_append,
    ``NamedFunctions.vmem_snoc, ``NamedFunctions.vmem_cons, ``write_through_cache_invariant, ``write_through_cache_safety]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} temporal replay declarations"
