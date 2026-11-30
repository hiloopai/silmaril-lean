module

import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Binders.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms
import Silmaril.Logic.Temporal.TLA.Data.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.CachePredicates

open Resolution DataElab Data.Tagged DataElab.NamedFunctions.Source

public abbrev cacheVar (i : Nat) : BindingId := .declared ⟨"WriteThroughCache", [.unit 0, .member i]⟩
public abbrev input (i : Nat) : BindingId := .declared ⟨"MemoryInterface", [.unit 1, .member i]⟩

meta section

open Lean
open Elab.Term (TermElabM elabTerm)

private abbrev root : ModuleId := "WriteThroughCache"
private abbrev interface : ModuleId := "MemoryInterface"

private def graph : TermElabM CheckedRegistry := do
  let some dir ← IO.getEnv "SILMARIL_TLA_VMEM_FIXTURES"
    | throwError "stage the six pinned files with tla-named-functions/check.py"
  let edges := [(root, root, [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId),
      (interface, interface), ("InternalMemory", "InternalMemory"), ("Memory", "Memory")]),
    ("Naturals", Sequences.naturalsId, []),
    ("Sequences", Sequences.sequencesId, [("Naturals", Sequences.naturalsId)]),
    (interface, interface, []), ("InternalMemory", "InternalMemory", [(interface, interface)]),
    ("Memory", "Memory", [(interface, interface), ("InternalMemory", "InternalMemory")])]
  let inputs ← edges.mapM fun (name, id, imports) => do
    let text ← IO.FS.readFile (System.FilePath.mk dir / (name ++ ".tla"))
    let source ← ofExcept ((Surface.Parser.parseModule text).mapError reprStr)
    unless source.name == name do throwError "expected source module {name}"
    return (id, ModuleInput.parsed source imports)
  let registry ← ofExcept ((resolveWith .namedFunctionInstanceSyntax inputs root).mapError reprStr)
  unless registry.modules.length == 6 &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throwError "expected the six intact parsed modules"
  return registry

private def requireRef (registry : CheckedRegistry) (site : Site) (id : BindingId) : TermElabM Unit := do
  let actual := ((registry.moduleAt site.moduleId).bind (·.referenceAt site.path)).map (·.target)
  unless actual == some id do
    throwError "unexpected origin at {reprStr site}: {reprStr actual}, expected {reprStr id}"

private def selected (registry : CheckedRegistry) (unit : Nat) (name : String) :
    TermElabM NamedFunctions.Source.Expr := do
  let site : Site := ⟨root, [.unit unit]⟩
  let id := BindingId.declared site
  let some checked := registry.moduleAt root | throwError "missing WriteThroughCache"
  let levels ← ofExcept ((Levels.check registry).mapError reprStr)
  unless (checked.bindingAt (.ident name)).map (·.id) == some id &&
      levels.expressionAt (site.child .body) == some (.fixed .state) do
    throwError "expected the original state declaration {name} at unit {unit}"
  -- This selector admits closed data expressions through action level. The
  -- check above restricts the selection to state level in the same registry.
  let result ← ofExcept ((lowerActionData registry 96 id).mapError reprStr)
  unless result.term.firstPrime.isNone do throwError "unexpected prime in {name}"
  return result.term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.Quantifier
deriving instance ToExpr for BinderPattern
deriving instance ToExpr for BinderMap
deriving instance ToExpr for Bounded

-- Reify the actual expansion so the equations below check its syntax and meaning.
private partial def quoteTerm (term : NamedFunctions.Source.Expr) : TermElabM Lean.Expr := do
  let signature := mkConst ``Sequences.signature
  let ctor := fun name => mkApp2 (mkConst name) signature (mkConst ``Fragment.collections)
  let type := ctor ``DataElab.Term
  let node := fun name fields => mkAppN (ctor name) fields
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  let terms := fun values => do Meta.mkListLit type (← values.mapM quoteTerm)
  match term with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .string _ s => return node ``Term.string #[enabled, toExpr s]
  | .mem neg l r => return node ``Term.mem #[toExpr neg, ← quoteTerm l, ← quoteTerm r]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quoteTerm l, ← quoteTerm r]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quoteTerm l, ← quoteTerm r]
  | .junction kind args => return node ``Term.junction #[toExpr kind, ← terms args]
  | .enum items => return node ``Term.enum #[← terms items]
  | .setUnion _ l r => return node ``Term.setUnion #[enabled, ← quoteTerm l, ← quoteTerm r]
  | .sUnion _ operand => return node ``Term.sUnion #[enabled, ← quoteTerm operand]
  | .cartesian _ factors => return node ``Term.cartesian #[enabled, ← terms factors]
  | .choose slot none pred =>
    return node ``Term.choose #[toExpr slot, ← Meta.mkAppOptM ``Option.none #[some type], ← quoteTerm pred]
  | .image slot bound result => return node ``Term.image #[toExpr slot, ← quoteTerm bound, ← quoteTerm result]
  | .functionSet _ site l r => return node ``Term.functionSet #[enabled, toExpr site, ← quoteTerm l, ← quoteTerm r]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .recordSet _ site fields =>
    let pair ← Meta.mkAppM ``Prod #[mkConst ``String, type]
    let values ← fields.mapM fun (name, value) => do Meta.mkAppM ``Prod.mk #[toExpr name, ← quoteTerm value]
    return node ``Term.recordSet #[enabled, toExpr site, ← Meta.mkListLit pair values]
  | .bounded _ kind groups pred =>
    let pair ← Meta.mkAppM ``Prod #[toTypeExpr (List BinderPattern), type]
    let domains ← groups.mapM fun (patterns, domain) => do Meta.mkAppM ``Prod.mk #[toExpr patterns, ← quoteTerm domain]
    return node ``Term.bounded #[enabled, toExpr kind, ← Meta.mkListLit pair domains, ← quoteTerm pred]
  | .external id arity _ args =>
    let .declared ⟨moduleId, [.member index]⟩ := id | throwError "unexpected external ID {reprStr id}"
    unless moduleId == Sequences.naturalsId && (index, arity) ∈ [(0, 0), (3, 2)] do
      throwError "expected only Nat and integer interval interpretations, got {reprStr (id, arity)}"
    let key ← elabTerm (← `(BindingId.declared ⟨Sequences.naturalsId, [Step.member $(quote index)]⟩)) none
    let expected ← Meta.mkEq (mkApp signature key) (toExpr (some arity))
    let admitted ← Meta.mkAuxTheorem expected (← Meta.mkEqRefl (toExpr (some arity)))
    return node ``Term.external #[key, toExpr arity, admitted, ← terms args]
  | other => throwError "unexpected expanded predicate term: {reprStr other}"

private def emit (unit : Nat) (name : String) : TermElabM Lean.Expr := do
  let registry ← graph
  if unit == 5 then
    let call : Site := ⟨root, [.unit 5, .body, .operand 4, .operand 1]⟩
    let product := call.child (.argument 0)
    let image : Site := ⟨Sequences.sequencesId, [.unit 1, .body, .operand 0]⟩
    requireRef registry call (.declared ⟨Sequences.sequencesId, [.unit 1]⟩)
    requireRef registry (product.child (.operand 0)) (.declared ⟨interface, [.unit 1, .member 3]⟩)
    requireRef registry (product.child (.operand 1)) (.declared ⟨interface, [.unit 2]⟩)
    requireRef registry ((image.child (.bound 0)).child .domain)
      (.declared ⟨Sequences.naturalsId, [.unit 0]⟩)
    requireRef registry ((image.child .body).child (.operand 0))
      (.declared ⟨Sequences.naturalsId, [.unit 11]⟩)
  else
    requireRef registry ⟨root, [.unit 6, .body, .body, .operand 0, .operand 0]⟩
      (.declared ⟨interface, [.unit 3]⟩)
  let original ← selected registry unit name
  quoteTerm original

end

private def originalType : Expr := by_elab emit 5 "TypeInvariant"
private def originalCoherence : Expr := by_elab emit 6 "Coherence"

private def requests : Expr := .setUnion rfl
  (.recordSet rfl ⟨"MemoryInterface", [.unit 2, .body, .operand 0]⟩
    [("op", .enum [.string rfl "Rd"]), ("adr", .rigid (input 4))])
  (.recordSet rfl ⟨"MemoryInterface", [.unit 2, .body, .operand 1]⟩
    [("op", .enum [.string rfl "Wr"]), ("adr", .rigid (input 4)), ("val", .rigid (input 5))])

private def noVal (slot : Nat) : Expr := .choose slot none (.mem true (.witness slot) (.rigid (input 5)))

private def queueRange : Expr := .sUnion rfl (.image 2
  (.external (.declared ⟨Sequences.naturalsId, [.member 0]⟩) 0 rfl [])
  (.functionSet rfl ⟨Sequences.sequencesId, [.unit 1, .body, .operand 0, .body]⟩
    (.external (.declared ⟨Sequences.naturalsId, [.member 3]⟩) 2 rfl [.numeral 1, .witness 2])
    (.cartesian rfl [.rigid (input 3), requests])))

private def typeClauses : List Expr :=
  let member := fun i => Term.mem false (.flexible (cacheVar i))
  let bound := fun i => [.unit 5, .body, .operand i, .operand 1]
  let home := fun path => Site.mk "WriteThroughCache" path
  let addresses := Term.rigid (input 4)
  let values := Term.rigid (input 5)
  let processors := Term.rigid (input 3)
  [member 0 (.functionSet rfl (home (bound 0)) addresses values),
   member 1 (.functionSet rfl (home (bound 1)) processors
     (.enum (["rdy", "busy", "waiting", "done"].map (Term.string rfl)))),
   member 2 (.functionSet rfl (home (bound 2)) processors
     (.setUnion rfl (.setUnion rfl requests values) (.enum [noVal 0]))),
   member 3 (.functionSet rfl (home (bound 3)) processors
     (.functionSet rfl (home (bound 3 ++ [.operand 1])) addresses
       (.setUnion rfl values (.enum [noVal 1])))),
   member 4 queueRange]

set_option maxRecDepth 4096 in
theorem typeInvariant_shape : originalType = .junction .conjunction typeClauses := rfl

private def cacheAt (processor : Nat) : Expr :=
  .index rfl (.index rfl (.flexible (cacheVar 3)) (.witness processor)) (.witness 2)

private def coherenceClause : Expr :=
  .logic .implies (.mem true (noVal 3) (.enum [cacheAt 0, cacheAt 1])) (.eq false (cacheAt 0) (cacheAt 1))

theorem coherence_shape : originalCoherence = .bounded rfl (.quant .forall)
    [([.name 0, .name 1], .rigid (input 3)), ([.name 2], .rigid (input 4))]
    coherenceClause := rfl

universe u

variable (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
  (sequence : SequencePolicy.{u}) (state : Valuation Value.{u})

private noncomputable def evaluate (term : Expr) (env : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations invalid) policy.booleans (Sequences.external policy sequence) state env

private def emptyEnv : Nat → Value.{u} := fun _ => .set .empty

@[expose] public noncomputable def requestSet (addresses values : SetData.{u}) : SetData.{u} :=
  (SetData.recordSet [("op", .enum [.string "Rd"]), ("adr", addresses)]).union
    (SetData.recordSet [("op", .enum [.string "Wr"]), ("adr", addresses), ("val", values)])

@[expose] public noncomputable def absent (policy : Tagged.Policy.{u}) (values : SetData.{u}) : Value.{u} :=
  policy.choice.choose (fun x => ¬ values.mem x)

theorem absent_outside_values (values : SetData.{u}) : ¬ values.mem (absent policy values) :=
  policy.choice.witness values.exists_not_mem

private theorem eval_noVal {values : SetData.{u}} (valuesAt : state.rigid (input 5) = .set values)
    (slot : Nat) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (noVal slot) env = absent policy values := by
  change policy.choice.choose _ = _
  apply Data.ChoicePolicy.congr
  intro x
  change policy.booleans.holds (policy.booleans.ofProp
    (¬ (withWitness env slot x slot).mem (state.rigid (input 5)))) ↔ ¬ values.mem x
  rw [Booleans.holds_ofProp]
  simp [withWitness, valuesAt]

private theorem eval_requests {addresses values : SetData.{u}}
    (addressesAt : state.rigid (input 4) = .set addresses) (valuesAt : state.rigid (input 5) = .set values)
    (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state requests env = .set (requestSet addresses values) := by
  simp [evaluate, requests, requestSet, Term.eval, Term.evalFields, Term.evalList,
    Operations.collection, Tagged.Policy.collectionOperations, Tagged.Policy.operations,
    addressesAt, valuesAt, Value.recordSet, Value.checkRecordSetFields, Value.decodeRecordSetBounds, Except.map]

private theorem eval_product {processors addresses values : SetData.{u}}
    (procAt : state.rigid (input 3) = .set processors) (addressesAt : state.rigid (input 4) = .set addresses)
    (valuesAt : state.rigid (input 5) = .set values) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (.cartesian rfl [.rigid (input 3), requests]) env =
      .set (.cartesian [processors, requestSet addresses values]) := by
  have product := Value.cartesian_sets [processors, requestSet addresses values]
  unfold evaluate
  rw [Term.eval, Term.evalList, Term.evalList, Term.evalList, Term.eval, procAt,
    ← evaluate, eval_requests policy invalid sequence state addressesAt valuesAt env]
  change (Value.cartesian [.set processors, .set (requestSet addresses values)]).getD
    (invalid (.cartesian [.set processors, .set (requestSet addresses values)])) = _
  exact congrArg (·.getD (invalid (.cartesian [.set processors, .set (requestSet addresses values)]))) product

private theorem seq_source (family : Value.{u} → Value.{u}) (elements : SetData.{u})
    (spec : ∀ n : Nat, family (.integer n) = .set ((SetData.intRange 1 n).functionSet elements)) :
    (policy.collectionOperations invalid).sUnion (.set (SetData.naturals.image family)) =
      .set elements.sequences := by
  have sets : ∀ member, (SetData.naturals.image family).mem member → ∃ t, Value.set t = member := by
    intro member hm
    obtain ⟨key, hk, rfl⟩ := SetData.mem_image.mp hm
    obtain ⟨n, rfl⟩ := SetData.mem_naturals.mp hk
    exact ⟨_, (spec n).symm⟩
  rw [policy.sUnion_set invalid policy.numeric _ sets]
  apply congrArg Value.set
  apply SetData.ext
  intro x
  simp only [SetData.mem_sUnion, SetData.mem_image, SetData.mem_naturals, SetData.mem_sequences]
  constructor
  · rintro ⟨t, ⟨key, ⟨n, rfl⟩, ht⟩, hx⟩
    rw [spec n] at ht
    exact ⟨n, Value.set_injective ht ▸ hx⟩
  · rintro ⟨n, hx⟩
    exact ⟨_, ⟨.integer n, ⟨n, rfl⟩, spec n⟩, hx⟩

private theorem eval_queueRange {processors addresses values : SetData.{u}}
    (procAt : state.rigid (input 3) = .set processors) (addressesAt : state.rigid (input 4) = .set addresses)
    (valuesAt : state.rigid (input 5) = .set values) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state queueRange env =
      .set ((SetData.cartesian [processors, requestSet addresses values]).sequences) := by
  let intervalId : BindingId := .declared ⟨Sequences.naturalsId, [.member 3]⟩
  let natId : BindingId := .declared ⟨Sequences.naturalsId, [.member 0]⟩
  let ext := Sequences.external policy sequence
  let family := fun n => (policy.collectionOperations invalid).functionSet
    ((ext intervalId 2 rfl).apply [.integer 1, n])
    (evaluate policy invalid sequence state (.cartesian rfl [.rigid (input 3), requests]) (withWitness env 2 n))
  change (policy.collectionOperations invalid).sUnion
    (policy.operations.image ((ext natId 0 rfl).apply []) family) = _
  have nat : (ext natId 0 (show Sequences.signature natId = some 0 from rfl)).apply [] =
      .set SetData.naturals := by
    simpa only [Sequences.numeric_apply, Tagged.Policy.naturals_apply] using
      Sequences.external_apply policy sequence (id := natId) (op := .inl .naturals) (by rfl) (by rfl) []
  rw [nat, Tagged.Policy.image_set]
  apply seq_source
  intro n
  have interval : (ext intervalId 2 (show Sequences.signature intervalId = some 2 from rfl)).apply
      [.integer 1, .integer n] = Value.interval policy.numeric (.integer 1) (.integer n) := by
    simpa only [Sequences.numeric_apply, Tagged.Policy.interval_apply] using
      Sequences.external_apply policy sequence (id := intervalId) (op := .inl .interval) (by rfl) (by rfl)
        [.integer 1, .integer n]
  simp only [family, interval, Value.interval_integer,
    eval_product policy invalid sequence state procAt addressesAt valuesAt]
  simp [Tagged.Policy.collectionOperations]

private theorem mem_queueEntry {processors requests : SetData.{u}} {entry : Value.{u}} :
    (SetData.cartesian [processors, requests]).mem entry ↔
      ∃ p r, processors.mem p ∧ requests.mem r ∧ Value.tuple [p, r] = entry := by
  rw [SetData.mem_cartesian]
  constructor
  · rintro ⟨_, h, eq⟩
    obtain ⟨p, _, hp, tail, rfl⟩ := List.forall₂_cons_right_iff.mp h
    obtain ⟨r, _, hr, last, rfl⟩ := List.forall₂_cons_right_iff.mp tail
    cases List.forall₂_nil_right_iff.mp last
    exact ⟨_, _, hp, hr, eq⟩
  · rintro ⟨p, r, hp, hr, eq⟩
    exact ⟨[p, r], .cons hp (.cons hr .nil), eq⟩

/-- The queue bound accepts arbitrary finite tuples with exact processor/request pair entries. -/
theorem queue_denotation {processors addresses values : SetData.{u}}
    (procAt : state.rigid (input 3) = .set processors) (addressesAt : state.rigid (input 4) = .set addresses)
    (valuesAt : state.rigid (input 5) = .set values) (candidate : Value.{u}) :
    candidate.mem (evaluate policy invalid sequence state queueRange emptyEnv) ↔
      ∃ entries : List Value.{u}, Value.tuple entries = candidate ∧
        ∀ entry ∈ entries, ∃ p r, processors.mem p ∧ (requestSet addresses values).mem r ∧
          Value.tuple [p, r] = entry := by
  rw [eval_queueRange policy invalid sequence state procAt addressesAt valuesAt,
    Value.mem_set, SetData.mem_sequences_iff_tuple]
  simp only [mem_queueEntry]

private theorem eval_mem (left right : Expr) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (.mem false left right) env = policy.booleans.ofProp
      ((evaluate policy invalid sequence state left env).mem (evaluate policy invalid sequence state right env)) := rfl

private theorem eval_funSet (site : Site) (left right : Expr) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (.functionSet rfl site left right) env =
      (policy.collectionOperations invalid).functionSet
        (evaluate policy invalid sequence state left env) (evaluate policy invalid sequence state right env) := rfl

private theorem eval_union (left right : Expr) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (.setUnion rfl left right) env =
      (policy.collectionOperations invalid).setUnion
        (evaluate policy invalid sequence state left env) (evaluate policy invalid sequence state right env) := rfl

private theorem eval_singleton (term : Expr) (env : Nat → Value.{u}) :
    evaluate policy invalid sequence state (.enum [term]) env =
      .set (SetData.enum [evaluate policy invalid sequence state term env]) := rfl

open Classical in
private theorem holds_conjunction (B : Booleans Value.{u}) (ps : List Prop) :
    B.holds (if B.falseValue ∈ ps.map B.ofProp then B.falseValue
      else if ∀ v ∈ ps.map B.ofProp, B.IsBoolean v then B.trueValue
      else B.invalid (.junction .conjunction) (ps.map B.ofProp)) ↔ ∀ p ∈ ps, p := by
  classical
  have allBoolean : ∀ v ∈ ps.map B.ofProp, B.IsBoolean v := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact B.isBoolean_ofProp p
  have bad : B.falseValue ∈ ps.map B.ofProp ↔ ¬ ∀ p ∈ ps, p := by
    constructor
    · intro h all
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
      exact B.not_holds_false (eq ▸ (B.holds_ofProp p).mpr (all p hp))
    · intro h
      by_contra absentFalse
      apply h
      intro p hp
      by_contra notP
      exact absentFalse (List.mem_map.mpr ⟨p, hp, by simp [notP]⟩)
  by_cases all : ∀ p ∈ ps, p
  · rw [ite_eq_right (fun h => (bad.mp h) all), ite_eq_left allBoolean]
    exact ⟨fun _ => all, fun _ => B.holds_true⟩
  · rw [ite_eq_left (bad.mpr all)]
    exact iff_of_false B.not_holds_false all

@[expose] public noncomputable def withAbsent (values : SetData.{u}) : SetData.{u} :=
  values.union (.enum [absent policy values])

@[expose] public noncomputable def controlSet : SetData.{u} :=
  .enum (["rdy", "busy", "waiting", "done"].map Value.string)

/-- Satisfaction of the original state predicate at unit 5. -/
public noncomputable def HoldsTypeInvariant : Prop :=
  policy.booleans.holds (evaluate policy invalid sequence state originalType emptyEnv)

/-- All five state conjuncts evaluated against the original declarations. -/
public theorem typeInvariant_denotation {processors addresses values : SetData.{u}}
    (procAt : state.rigid (input 3) = .set processors) (addressesAt : state.rigid (input 4) = .set addresses)
    (valuesAt : state.rigid (input 5) = .set values) :
    HoldsTypeInvariant policy invalid sequence state ↔
      (addresses.functionSet values).mem (state.flexible (cacheVar 0)) ∧
      (processors.functionSet controlSet).mem (state.flexible (cacheVar 1)) ∧
      (processors.functionSet (((requestSet addresses values).union values).union
        (.enum [absent policy values]))).mem (state.flexible (cacheVar 2)) ∧
      (processors.functionSet (addresses.functionSet (withAbsent policy values))).mem
        (state.flexible (cacheVar 3)) ∧
      ∃ entries : List Value.{u}, Value.tuple entries = state.flexible (cacheVar 4) ∧
        ∀ entry ∈ entries, ∃ p r, processors.mem p ∧ (requestSet addresses values).mem r ∧
          Value.tuple [p, r] = entry := by
  classical
  rw [HoldsTypeInvariant, typeInvariant_shape]
  let B := policy.booleans
  let valuesOf := fun (ts : List Expr) => Term.evalList (policy.collectionOperations invalid) B
    (Sequences.external policy sequence) state ts emptyEnv state.flexible
  change B.holds (if B.falseValue ∈ valuesOf typeClauses then B.falseValue
    else if ∀ v ∈ valuesOf typeClauses, B.IsBoolean v then B.trueValue
    else B.invalid (.junction .conjunction) (valuesOf typeClauses)) ↔ _
  have list_eval (ts : List Expr) : valuesOf ts = ts.map (fun t =>
      evaluate policy invalid sequence state t emptyEnv) := by
    induction ts with
    | nil => rfl
    | cons head _ ih => exact congrArg (List.cons (evaluate policy invalid sequence state head emptyEnv)) ih
  rw [list_eval]
  simp only [typeClauses, List.map_cons, List.map_nil, eval_mem, eval_funSet, eval_union, eval_singleton,
    eval_requests policy invalid sequence state addressesAt valuesAt,
    eval_noVal policy invalid sequence state valuesAt]
  have rigid (id : BindingId) : evaluate policy invalid sequence state (.rigid id) emptyEnv = state.rigid id := rfl
  have flexible (id : BindingId) :
      evaluate policy invalid sequence state (.flexible id) emptyEnv = state.flexible id := rfl
  have control : evaluate policy invalid sequence state
      (.enum [.string rfl "rdy", .string rfl "busy", .string rfl "waiting", .string rfl "done"])
      emptyEnv = .set controlSet := rfl
  simp only [rigid, flexible, procAt, addressesAt, valuesAt, control, Tagged.Policy.setUnion_set]
  have funSet (s t : SetData.{u}) : (policy.collectionOperations invalid).functionSet (.set s) (.set t) =
      .set (s.functionSet t) := by simp [Tagged.Policy.collectionOperations]
  simp only [funSet, Value.mem_set]
  let all := [
    (addresses.functionSet values).mem (state.flexible (cacheVar 0)),
    (processors.functionSet controlSet).mem (state.flexible (cacheVar 1)),
    (processors.functionSet (((requestSet addresses values).union values).union
      (.enum [absent policy values]))).mem (state.flexible (cacheVar 2)),
    (processors.functionSet (addresses.functionSet (withAbsent policy values))).mem (state.flexible (cacheVar 3)),
    (state.flexible (cacheVar 4)).mem (evaluate policy invalid sequence state queueRange emptyEnv)]
  change B.holds (if B.falseValue ∈ all.map B.ofProp then B.falseValue
    else if ∀ v ∈ all.map B.ofProp, B.IsBoolean v then B.trueValue
    else B.invalid (.junction .conjunction) (all.map B.ofProp)) ↔ _
  rw [holds_conjunction]
  simp only [all, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    queue_denotation policy invalid sequence state procAt addressesAt valuesAt]

@[expose] public noncomputable def readCache (p a : Value.{u}) : Value.{u} :=
  ((state.flexible (cacheVar 3)).apply policy.numeric p).apply policy.numeric a

private theorem holds_implies (B : Booleans Value.{u}) (p q : Prop) :
    B.holds (Logic.implies.eval B (B.ofProp p) (B.ofProp q)) ↔ (p → q) := by
  classical
  have diff : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.ofProp, Booleans.IsBoolean, hp, hq, diff, Ne.symm diff,
      B.holds_true, B.not_holds_false]

private theorem coherence_clause {values : SetData.{u}}
    (valuesAt : state.rigid (input 5) = .set values) (env : Nat → Value.{u}) :
    policy.booleans.holds (evaluate policy invalid sequence state coherenceClause env) ↔
      (absent policy values ≠ readCache policy state (env 0) (env 2) →
      absent policy values ≠ readCache policy state (env 1) (env 2) →
      readCache policy state (env 0) (env 2) = readCache policy state (env 1) (env 2)) := by
  let p := readCache policy state (env 0) (env 2)
  let q := readCache policy state (env 1) (env 2)
  let B := policy.booleans
  change B.holds (Logic.implies.eval B (B.ofProp
    (¬ (evaluate policy invalid sequence state (noVal 3) env).mem (.set (SetData.enum [p, q]))))
    (B.ofProp (p = q))) ↔ _
  rw [holds_implies, eval_noVal policy invalid sequence state valuesAt]
  simp only [Value.mem_set, SetData.mem_enum, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
  rfl

/-- Satisfaction of the original state predicate at unit 6. -/
public noncomputable def HoldsCoherence : Prop :=
  policy.booleans.holds (evaluate policy invalid sequence state originalCoherence emptyEnv)

/-- Two processors' cache values at the same address agree whenever both are present. -/
public theorem coherence_denotation {processors addresses values : SetData.{u}}
    (procAt : state.rigid (input 3) = .set processors) (addressesAt : state.rigid (input 4) = .set addresses)
    (valuesAt : state.rigid (input 5) = .set values) :
    HoldsCoherence policy invalid sequence state ↔
      ∀ p q a, processors.mem p → processors.mem q → addresses.mem a →
        absent policy values ≠ readCache policy state p a →
        absent policy values ≠ readCache policy state q a →
        readCache policy state p a = readCache policy state q a := by
  rw [HoldsCoherence, coherence_shape]
  let B := policy.booleans
  change B.holds (B.ofProp (Bounded.quantify (policy.collectionOperations invalid) .forall
    (fun env => B.holds (evaluate policy invalid sequence state coherenceClause env))
    [(.name 0, state.rigid (input 3)), (.name 1, state.rigid (input 3)), (.name 2, state.rigid (input 4))]
    emptyEnv)) ↔ _
  rw [Booleans.holds_ofProp]
  dsimp only [B]
  simp only [Bounded.quantify, BinderPattern.bind, Option.some.injEq,
    procAt, addressesAt, Tagged.Policy.collectionOperations, Tagged.Policy.operations, Value.mem_set,
    coherence_clause policy invalid sequence state valuesAt]
  simp [withWitness]
  exact ⟨fun h p q a hp hq ha => h p hp q hq a ha, fun h p hp q hq a ha => h p q a hp hq ha⟩

open Lean in
run_cmd do
  let declarations := [``typeInvariant_shape, ``coherence_shape, ``absent_outside_values,
    ``queue_denotation, ``typeInvariant_denotation, ``coherence_denotation, ``lowerActionData,
    ``Tagged.Policy.sUnion_set, ``SetData.mem_sUnion, ``SetData.mem_cartesian,
    ``SetData.mem_sequences_iff_tuple, ``SetData.mem_recordSet]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Intact WriteThroughCache units 5 and 6, queue and state equations, and axiom audit passed"

end Silmaril.Logic.Temporal.TLA.CachePredicates
