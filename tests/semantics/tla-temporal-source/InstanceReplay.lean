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

private def memInt : BindingId := .declared ⟨"MemoryInterface", [.unit 0, .member 0]⟩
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

run_cmd do
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned Memory fixture directory is required"
  let registry ← memoryGraph dir
  let id : BindingId := .declared ⟨"MemoryHost", [.unit 1]⟩
  let form ← ofExcept (selected registry id)
  let .flexQuant .exists mem (.flexQuant .exists ctl (.flexQuant .exists buf
      (.binary .and (.state _) (.alwaysBracket (.data next) observations)))) := form
    | throwError "expected the original Memory.Spec hiding, initialization and bracketed next action"
  let spec : Site := ⟨"Memory", [.unit 1, .body]⟩
  unless [mem, ctl, buf] == ([0, 1, 2].map fun i => .declared (spec.child (.binder i))) do
    throwError "unexpected hidden coordinates in original Memory.Spec"
  let .bounded _ (.quant .exists) _ (.logic .or (.logic .or
      (.junction .conjunction [_, request, _]) (.junction .conjunction [_, _, _, _, _]))
      (.junction .conjunction [_, _, _, _])) := next.term
    | throwError "expected the original INext disjunction of Req, Do and Rsp"
  let .bounded _ (.quant .exists) [(_, .setUnion _ (.recordSet _ read _) (.recordSet _ write _))] _ := request
    | throwError "expected Req to use MReq's union as its bound"
  let mreq : Site := ⟨"MemoryInterface", [.unit 2, .body]⟩
  unless [read, write] == [mreq.child (.operand 0), mreq.child (.operand 1)] do
    throwError "unexpected record-set origins in Req's bound"
  let observed ← observations.mapM fun e => match e.term with
    | .flexible id => pure id
    | _ => throwError "expected a flexible observation in original Memory.Spec"
  unless observed == [memInt, mem, ctl, buf] do
    throwError "unexpected observation tuple in original Memory.Spec"
  logInfo "Full original Memory.Spec lowered with IInit, INext and all three hidden variables"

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

-- Quote the production lowering so the kernel checks its behavior equations.
-- Only the constructors used by the admitted source and controls are needed.
private partial def quoteData (term : CheckedTerm) : MetaM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[mkConst ``signature, mkConst ``Fragment.collections] ++ fields)
  let type := node ``DataElab.Term #[]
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
  | .enum items => return node ``Term.enum #[← Meta.mkListLit type (← items.mapM quoteData)]
  | .setUnion _ l r => return node ``Term.setUnion #[proof, ← quoteData l, ← quoteData r]
  | .recordSet _ site fields =>
    let fieldType ← Meta.mkAppM ``Prod #[mkConst ``String, type]
    let entries ← fields.mapM fun (name, value) => do
      Meta.mkAppM ``Prod.mk #[toExpr name, ← quoteData value]
    return node ``Term.recordSet #[proof, toExpr site, ← Meta.mkListLit fieldType entries]
  | .functionSet _ site l r => return node ``Term.functionSet #[proof, toExpr site, ← quoteData l, ← quoteData r]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quoteData bound, ← quoteData body]
  | .choose slot none body =>
    let bound := mkApp (mkConst ``Option.none [0]) (node ``DataElab.Term #[])
    return node ``Term.choose #[toExpr slot, bound, ← quoteData body]
  | _ => throwError "unexpected replayed data term: {reprStr term}"

private def quoteScoped (e : ScopedExpr signature .collections) : MetaM Lean.Expr :=
  do Meta.mkAppM ``ScopedExpr.mk #[← quoteData e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private partial def quotePredicate : Predicate signature .collections → MetaM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped e]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Predicate) (mkConst ``signature) (mkConst ``Fragment.collections)
    Meta.mkAppM ``Predicate.junction #[toExpr kind, ← Meta.mkListLit type (← items.mapM quotePredicate)]
  | _ => throwError "unexpected replayed predicate"

private partial def quoteForm : CheckedForm → MetaM Lean.Expr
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

private theorem memory_request_mem (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (external : ExternalInterpretation V signature) (v : Valuation V) (witnesses : Nat → V)
    (target : State V) (request : V) (addresses values : SetData.{0})
    (adr : v.rigid (interfaceConstant 4) = .set addresses)
    (val : v.rigid (interfaceConstant 5) = .set values) :
    request.mem (memoryRequest.eval (policy.collectionOperations invalid) policy.booleans
      external v witnesses target) ↔
    (SetData.recordSet [("op", SetData.enum [.string "Rd"]), ("adr", addresses)]).mem request ∨
    (SetData.recordSet [("op", SetData.enum [.string "Wr"]),
      ("adr", addresses), ("val", values)]).mem request := by
  simp [memoryRequest, Term.eval, Term.evalFields, Term.evalList, Operations.collection,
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

open Lean in
run_cmd do
  let declarations := [``scope_denotation, ``scalar_denotation, ``union_scope_denotation,
    ``memory_init_denotation, ``memory_request_mem, ``lowerFormula, ``SetData.mem_union,
    ``Tagged.Policy.setUnion_set, ``Tagged.Policy.setUnion_of_asSet_none]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} temporal replay declarations"
