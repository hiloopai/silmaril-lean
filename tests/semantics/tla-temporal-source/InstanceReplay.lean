module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged
public import Lean
public meta import Lean
meta import all Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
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

private def checkedMemoryNext (registry : CheckedRegistry) : Except String
    (ScopedExpr signature .collections) := do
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
  return next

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
private partial def quoteData (term : CheckedTerm) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[mkConst ``signature, mkConst ``Fragment.collections] ++ fields)
  let type := node ``DataElab.Term #[]
  let quoteTerms := fun items => do Meta.mkListLit type (← items.mapM quoteData)
  let proof ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .boolean value => return node ``Term.boolean #[toExpr value]
  | .string _ value => return node ``Term.string #[proof, toExpr value]
  | .prime site t => return node ``Term.prime #[toExpr site, ← quoteData t]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quoteData l, ← quoteData r]
  | .mem neg l r => return node ``Term.mem #[toExpr neg, ← quoteData l, ← quoteData r]
  | .enum items => return node ``Term.enum #[← quoteTerms items]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quoteData l, ← quoteData r]
  | .junction kind items => return node ``Term.junction #[toExpr kind, ← quoteTerms items]
  | .ite condition yes no => return node ``Term.ite #[← quoteData condition, ← quoteData yes, ← quoteData no]
  | .bounded _ kind groups body =>
    let groupType ← Meta.mkAppM ``Prod #[toTypeExpr (List BinderPattern), type]
    let entries ← groups.mapM fun (patterns, domain) => do
      Meta.mkAppM ``Prod.mk #[toExpr patterns, ← quoteData domain]
    return node ``Term.bounded #[proof, toExpr kind, ← Meta.mkListLit groupType entries, ← quoteData body]
  | .setUnion _ l r => return node ``Term.setUnion #[proof, ← quoteData l, ← quoteData r]
  | .recordSet _ site fields =>
    let fieldType ← Meta.mkAppM ``Prod #[mkConst ``String, type]
    let entries ← fields.mapM fun (name, value) => do
      Meta.mkAppM ``Prod.mk #[toExpr name, ← quoteData value]
    return node ``Term.recordSet #[proof, toExpr site, ← Meta.mkListLit fieldType entries]
  | .functionSet _ site l r => return node ``Term.functionSet #[proof, toExpr site, ← quoteData l, ← quoteData r]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quoteData bound, ← quoteData body]
  | .index _ fn key => return node ``Term.index #[proof, ← quoteData fn, ← quoteData key]
  | .tuple _ items => return node ``Term.tuple #[proof, ← quoteTerms items]
  | .except _ root clauses =>
    let listType ← Meta.mkAppM ``List #[type]
    let restType ← Meta.mkAppM ``Prod #[listType, type]
    let clauseType ← Meta.mkAppM ``Prod #[mkConst ``Nat, restType]
    let entries ← clauses.mapM fun (slot, keys, body) => do
      let rest ← Meta.mkAppM ``Prod.mk #[← quoteTerms keys, ← quoteData body]
      Meta.mkAppM ``Prod.mk #[toExpr slot, rest]
    return node ``Term.except #[proof, ← quoteData root, ← Meta.mkListLit clauseType entries]
  | .external id arity _ args =>
    let key := toExpr id
    let expected ← Meta.mkEq (mkApp (mkConst ``signature) key) (toExpr (some arity))
    let admitted ← Elab.Term.elabTerm (← `(by
      first | exact ite_eq_left (Or.inl rfl) | exact ite_eq_left (Or.inr rfl))) (some expected)
    return node ``Term.external #[key, toExpr arity, admitted, ← quoteTerms args]
  | .choose slot none body =>
    let bound := mkApp (mkConst ``Option.none [0]) (node ``DataElab.Term #[])
    return node ``Term.choose #[toExpr slot, bound, ← quoteData body]
  | _ => throwError "unexpected replayed data term: {reprStr term}"

private def quoteScoped (e : ScopedExpr signature .collections) : Elab.Term.TermElabM Lean.Expr :=
  do Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePredicate : Predicate signature .collections → Elab.Term.TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped e]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Predicate) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Predicate.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM quotePredicate)]
  | _ => throwError "unexpected replayed predicate"

private partial def quoteForm : CheckedForm → Elab.Term.TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePredicate p]
  | .binary op p q => do Meta.mkAppM ``Form.binary #[toExpr op, ← quoteForm p, ← quoteForm q]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Form) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM quoteForm)]
  | .flexQuant kind id p => do Meta.mkAppM ``Form.flexQuant #[toExpr kind, toExpr id, ← quoteForm p]
  | .alwaysBracket p obs => do
    let type := mkApp2 (mkConst ``ScopedExpr) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Form.alwaysBracket #[← quotePredicate p, ← Meta.mkListLit type (← obs.mapM quoteScoped)]
  | _ => throwError "unexpected replayed formula"

end

private noncomputable def memoryInit : CheckedForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  quoteForm (← Lean.ofExcept (memorySlice registry))

private noncomputable def memoryNext : ScopedExpr signature .collections := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let next ← Lean.ofExcept (checkedMemoryNext registry)
  Lean.logInfo "Full original Memory.Spec lowered with IInit, INext and all three hidden variables"
  quoteScoped next

private noncomputable def scopeControl : CheckedForm := by_elab
  quoteForm (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 2]⟩))))

private noncomputable def scalarControl : CheckedForm := by_elab
  quoteForm (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 5]⟩))))

private noncomputable def unionControl : CheckedForm := by_elab
  quoteForm (← Lean.ofExcept (genericGraph >>= (selected · (.declared ⟨"Host", [.unit 8]⟩))))

private noncomputable def memoryRequest : CheckedTerm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let id : BindingId := .declared ⟨"MemoryInterface", [.unit 2]⟩
  let expression ← Lean.ofExcept ((Collections.lowerState registry [] signature 96 id).mapError reprStr)
  quoteData expression.term

private abbrev V := Value.{0}
private abbrev S := State V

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

private def RequestSchema (addresses values : SetData.{0}) (request : V) : Prop :=
  (SetData.recordSet [("op", SetData.enum [.string "Rd"]), ("adr", addresses)]).mem request ∨
  (SetData.recordSet [("op", SetData.enum [.string "Wr"]),
    ("adr", addresses), ("val", values)]).mem request

private theorem memory_request_mem (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (v : Valuation V) (witnesses : Nat → V)
    (target : State V) (request : V) (addresses values : SetData.{0})
    (adr : v.rigid (interfaceConstant 4) = .set addresses)
    (val : v.rigid (interfaceConstant 5) = .set values) :
    request.mem (memoryRequest.eval (policy.collectionOperations invalid) policy.booleans
      external v witnesses target) ↔
    RequestSchema addresses values request := by
  simp [RequestSchema, memoryRequest, Term.eval, Term.evalFields, Term.evalList, Operations.collection,
    Tagged.Policy.collectionOperations, Tagged.Policy.operations,
    Value.recordSet, Value.checkRecordSetFields, Value.decodeRecordSetBounds, Except.map, adr, val]

private noncomputable def memoryInitialized (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (s : ((S × V) × V) × V) : Prop :=
  let ops := policy.collectionOperations invalid
  let proc := ρ (interfaceConstant 3)
  let val := ρ (interfaceConstant 5)
  let noVal := policy.choice.choose (fun value => ¬Value.mem value val)
  Value.mem s.1.1.2 (ops.functionSet (ρ (interfaceConstant 4)) val) ∧
  s.1.2 = ops.function proc (fun _ => Value.string "rdy") ∧
  s.2 = ops.function proc (fun _ => noVal) ∧
  Value.mem (s.1.1.1 memInt) (ρ (interfaceConstant 2))

open Classical in
private theorem holds_four (B : Booleans V) (p q r s : Prop) :
    B.holds (if B.falseValue ∈ [B.ofProp p, B.ofProp q, B.ofProp r, B.ofProp s] then B.falseValue
      else if ∀ v ∈ [B.ofProp p, B.ofProp q, B.ofProp r, B.ofProp s], B.IsBoolean v then B.trueValue
      else B.invalid (.junction .conjunction) [B.ofProp p, B.ofProp q, B.ofProp r, B.ofProp s]) ↔
    p ∧ q ∧ r ∧ s := by
  classical
  have distinct : B.falseValue ≠ B.trueValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;>
    simp_all [Booleans.ofProp, Booleans.IsBoolean, B.holds_true, B.not_holds_false]

private theorem memory_init_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (σ : Behavior S) :
    (memoryInit.toFormula (interpretation policy invalid external) ρ).Sat σ ↔
      hide (hide (hide (fun τ => memoryInitialized policy invalid ρ (τ 0)))) σ := by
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
  simp only [Formula.Sat, Formula.Holds, Predicate.actionIn, Predicate.evalIn, Predicate.evalListIn,
    ScopedExpr.eval, Term.eval, interpretation, Bool.false_eq_true, eq_self, ite_false, ite_true]
  erw [holds_four]
  simp [memoryInitialized, extendState, Booleans.holds_ofProp, Operations.base,
    Tagged.Policy.collectionOperations, Tagged.Policy.operations, Operations.collection,
    memInt, withWitness]

private structure MemoryBranches (sig : ExternalSignature) where
  processorSlot : Nat
  req : Term sig .collections
  doStep : Term sig .collections
  rsp : Term sig .collections

private def splitMemoryNext {sig : ExternalSignature} : Term sig .collections → Option (MemoryBranches sig)
  | .bounded _ (.quant .exists) [([.name slot], _)] (.logic .or (.logic .or req step) rsp) =>
    some ⟨slot, req, step, rsp⟩
  | _ => none

private noncomputable def memoryBranches : MemoryBranches signature :=
  (splitMemoryNext memoryNext.term).get (by rfl)

private def memoryCoordinate (i : Nat) : BindingId := .declared ⟨"Memory", [.unit 1, .body, .binder i]⟩

private noncomputable def interfaceCall (external : ExternalInterpretation V signature) (i : Nat)
    (admitted : signature (interfaceConstant i) = some 4) (p data current next : V) : V :=
  (external (interfaceConstant i) 4 admitted).apply [p, data, current, next]

private noncomputable abbrev send (external : ExternalInterpretation V signature) :=
  interfaceCall external 0 (ite_eq_left (Or.inl rfl))
private noncomputable abbrev reply (external : ExternalInterpretation V signature) :=
  interfaceCall external 1 (ite_eq_left (Or.inr rfl))

private def BooleanInterface (policy : Tagged.Policy) (call : V → V → V → V → V) : Prop :=
  ∀ p data current next, policy.booleans.IsBoolean (call p data current next)

private noncomputable def reqStep (policy : Tagged.Policy) (external : ExternalInterpretation V signature)
    (addresses values : SetData.{0}) (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let update := Value.update policy.numeric
  let mem := memoryCoordinate 0
  let ctl := memoryCoordinate 1
  let buf := memoryCoordinate 2
  apply (s ctl) p = .string "rdy" ∧
    (∃ request, RequestSchema addresses values request ∧
      (send external p request (s memInt) (t memInt)).isTrue ∧
      t buf = update (s buf) p request ∧
      t ctl = update (s ctl) p (.string "busy")) ∧
    t mem = s mem

open Classical in
private noncomputable def doStep (policy : Tagged.Policy) (ρ : RigidEnv V) (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let update := Value.update policy.numeric
  let mem := memoryCoordinate 0
  let ctl := memoryCoordinate 1
  let buf := memoryCoordinate 2
  let request := apply (s buf) p
  let address := apply request (.string "adr")
  let write := apply request (.string "op") = .string "Wr"
  let noVal := policy.choice.choose (fun v => ¬v.mem (ρ (interfaceConstant 5)))
  apply (s ctl) p = .string "busy" ∧
    t mem = (if write then update (s mem) address (apply request (.string "val")) else s mem) ∧
    t buf = update (s buf) p (if write then noVal else apply (s mem) address) ∧
    t ctl = update (s ctl) p (.string "done") ∧
    t memInt = s memInt

private noncomputable def rspStep (policy : Tagged.Policy) (external : ExternalInterpretation V signature)
    (s t : S) (p : V) : Prop :=
  let apply := Value.apply policy.numeric
  let mem := memoryCoordinate 0
  let ctl := memoryCoordinate 1
  let buf := memoryCoordinate 2
  apply (s ctl) p = .string "done" ∧
    (reply external p (apply (s buf) p) (s memInt) (t memInt)).isTrue ∧
    t ctl = Value.update policy.numeric (s ctl) p (.string "rdy") ∧
    Value.tuple [t mem, t buf] = Value.tuple [s mem, s buf]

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

private theorem or_ofProp (B : Booleans V) (p q : Prop) :
    Logic.or.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (p ∨ q) := by
  classical
  have distinct : B.falseValue ≠ B.trueValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq, distinct, B.not_holds_false]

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

private theorem memory_do_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) :
    evalMemory policy invalid external ρ s t (withWitness witnesses memoryBranches.processorSlot p)
      memoryBranches.doStep = policy.booleans.ofProp (doStep policy ρ s t p) := by
  classical
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, Option.get,
    Term.eval, Term.evalList, Term.evalClauses, withWitness,
    Bool.false_eq_true, ite_false, ite_true]
  erw [conjunction_value]
  · simp [doStep, Booleans.holds_ofProp, Operations.base, Operations.collection,
      Tagged.Policy.collectionOperations, Tagged.Policy.operations, memoryCoordinate,
      Value.updateClauses, Value.updatePath, Booleans.isBoolean_ofProp]
    rfl
  · simp [Booleans.isBoolean_ofProp]

private theorem memory_rsp_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) (replyBoolean : BooleanInterface policy (reply external)) :
    evalMemory policy invalid external ρ s t (withWitness witnesses memoryBranches.processorSlot p)
      memoryBranches.rsp = policy.booleans.ofProp (rspStep policy external s t p) := by
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, Option.get,
    Term.eval, Term.evalList, Term.evalClauses, withWitness,
    Bool.false_eq_true, ite_false, ite_true]
  erw [conjunction_value]
  · simp [rspStep, Booleans.holds_ofProp, Operations.collection, Tagged.Policy.collectionOperations,
      memoryCoordinate, Value.updateClauses, Value.updatePath]
    rfl
  · simp [Booleans.isBoolean_ofProp]
    exact replyBoolean _ _ _ _

private theorem memory_req_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (witnesses : Nat → V) (p : V) (addresses values : SetData.{0})
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external)) :
    evalMemory policy invalid external ρ s t (withWitness witnesses memoryBranches.processorSlot p)
      memoryBranches.req = policy.booleans.ofProp (reqStep policy external addresses values s t p) := by
  simp only [evalMemory, memoryBranches, splitMemoryNext, memoryNext, Option.get]
  rw [eval_conjunction]
  · simp only [Term.evalList, eval_exists_name, List.forall_mem_cons, List.not_mem_nil,
      false_implies, Booleans.holds_ofProp]
    unfold reqStep
    congr 1
    apply propext
    refine and_congr ?_ (and_congr (exists_congr fun request => and_congr ?_ ?_) ?_)
    · simp [Term.eval, withWitness, Booleans.holds_ofProp, Operations.collection,
        Tagged.Policy.collectionOperations, memoryCoordinate]
    · exact memory_request_mem policy invalid external ⟨ρ, s⟩ _ t request addresses values adr val
    · rw [eval_conjunction]
      · simp [Term.evalList, Term.eval, Term.evalClauses, withWitness, Booleans.holds_ofProp,
          Operations.collection, Tagged.Policy.collectionOperations, Value.updateClauses,
          Value.updatePath, memoryCoordinate]
        exact fun _ _ => Iff.rfl
      · simp [Term.evalList, Term.eval, withWitness, Booleans.isBoolean_ofProp]
        exact sendBoolean _ _ _ _
    · simp [Term.eval, Booleans.holds_ofProp, memoryCoordinate]
  · simp [Term.evalList, Term.eval, Booleans.isBoolean_ofProp]

private theorem memory_next_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) (s t : S)
    (processes addresses values : SetData.{0}) (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses) (val : ρ (interfaceConstant 5) = .set values)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external)) :
    (Predicate.data memoryNext).toAction (interpretation policy invalid external) ρ s t ↔
      ∃ p, processes.mem p ∧
        (reqStep policy external addresses values s t p ∨ doStep policy ρ s t p ∨ rspStep policy external s t p) := by
  let witnesses : Nat → V := fun _ => .set (SetData.enum [])
  change policy.booleans.holds (evalMemory policy invalid external ρ s t witnesses memoryNext.term) ↔ _
  have shape : memoryNext.term = .bounded rfl (.quant .exists)
      [([.name memoryBranches.processorSlot], .rigid (interfaceConstant 3))]
      (.logic .or (.logic .or memoryBranches.req memoryBranches.doStep) memoryBranches.rsp) := rfl
  rw [shape]
  unfold evalMemory
  rw [eval_exists_name, Booleans.holds_ofProp]
  simp only [Term.eval, Tagged.Policy.collectionOperations, Tagged.Policy.operations, proc, Value.mem_set]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  let w := withWitness witnesses memoryBranches.processorSlot p
  let eval := evalMemory policy invalid external ρ s t w
  change policy.booleans.holds (Logic.or.eval policy.booleans
    (Logic.or.eval policy.booleans (eval memoryBranches.req) (eval memoryBranches.doStep))
    (eval memoryBranches.rsp)) ↔ _
  simp only [eval, w, memory_req_denotation policy invalid external ρ s t witnesses p addresses values adr val
    sendBoolean, memory_do_denotation, memory_rsp_denotation policy invalid external ρ s t witnesses p replyBoolean,
    or_ofProp, Booleans.holds_ofProp, or_assoc]

open Lean in
run_cmd do
  let declarations := [``scope_denotation, ``scalar_denotation, ``union_scope_denotation,
    ``memory_init_denotation, ``memory_request_mem, ``memory_req_denotation, ``memory_do_denotation,
    ``memory_rsp_denotation, ``memory_next_denotation, ``Booleans.isBoolean_ofProp, ``lowerFormula, ``SetData.mem_union,
    ``Tagged.Policy.setUnion_set, ``Tagged.Policy.setUnion_of_asSet_none]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} temporal replay declarations"
