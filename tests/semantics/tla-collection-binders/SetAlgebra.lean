module

import all Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Binders.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! Denotation of the definitions selected from the adjacent TLA+ source. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.CollectionSetAlgebra

open Resolution Data.Tagged Collections Tagged

private meta def noPrimitives : ExternalSignature := fun _ => none

private meta def source : String := include_str "SetAlgebra.tla"
private meta def unicode : String := include_str "SetAlgebraUnicode.tla"

private meta def registryFor (text : String) : Except String CheckedRegistry := do
  let parsed ← (Surface.Parser.parseModule text).mapError reprStr
  (Resolution.resolve [("sets", .parsed parsed [])] "sets").mapError reprStr

private meta def binding (registry : CheckedRegistry) (name : String) : Except String BindingId := do
  let some bound := (registry.moduleAt registry.root).bind (·.bindingAt (.ident name))
    | throw s!"missing definition {name}"
  return bound.id

private meta def lower (text name : String) (level : Levels.Level) :
    Except String (CheckedExpr noPrimitives .collections) := do
  let registry ← registryFor text
  let id ← binding registry name
  let levels ← (Levels.check registry []).mapError reprStr
  unless (levels.operatorAt id).map (·.result.floor) == some level do
    throw s!"unexpected level for {name}"
  if level == .action then
    let checked ← (Collections.lowerAction registry [] noPrimitives 40 id).mapError reprStr
    unless checked.expression.term.firstPrime.isSome do
      throw s!"expected the expanded action {name} to contain prime"
    match Collections.lowerState registry [] noPrimitives 40 id with
    | .error (.wrongLevel _ .state .action) => return checked.expression
    | _ => throw s!"state selection must reject action {name}"
  else (Collections.lowerState registry [] noPrimitives 40 id).mapError reprStr

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

-- Quote the term returned by the selector. Lean checks its scope proof by reduction.
private partial def quoteTerm (term : Term noPrimitives .collections) :
    Elab.Term.TermElabM Lean.Expr := do
  let head := fun name => mkApp2 (mkConst name) (mkConst ``noPrimitives) (mkConst ``Fragment.collections)
  let node := fun name args => mkAppN (head name) args
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let binary := fun name l r => do
    return node name #[enabled, ← quoteTerm l, ← quoteTerm r]
  match term with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .prime site arg => return node ``Term.prime #[toExpr site, ← quoteTerm arg]
  | .enum args => return node ``Term.enum #[← terms args]
  | .setInter _ l r => binary ``Term.setInter l r
  | .setDiff _ l r => binary ``Term.setDiff l r
  | .subsetEq _ l r => binary ``Term.subsetEq l r
  | .powerset _ arg => return node ``Term.powerset #[enabled, ← quoteTerm arg]
  | .sUnion _ arg => return node ``Term.sUnion #[enabled, ← quoteTerm arg]
  | .cartesian _ args => return node ``Term.cartesian #[enabled, ← terms args]
  | other => throwError "unexpected expanded term: {reprStr other}"

private def emit (name : String) (level : Levels.Level := .constant) (text : String := source) :
    Elab.Term.TermElabM Lean.Expr := do
  let checked ← ofExcept (lower text name level)
  let expression := mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``noPrimitives)
    (mkConst ``Fragment.collections) (← quoteTerm checked.term) (← Meta.mkEqRefl (toExpr true))
  if level == .action then
    return mkApp2 (mkConst ``CheckedAction.mk) (mkConst ``noPrimitives) expression
  else return expression

end

private noncomputable def intersection : CheckedExpr noPrimitives .collections := by_elab emit "Intersection"
private noncomputable def difference : CheckedExpr noPrimitives .collections := by_elab emit "Difference"
private noncomputable def included : CheckedExpr noPrimitives .collections := by_elab emit "Included"
private noncomputable def power : CheckedExpr noPrimitives .collections := by_elab emit "Power"
private noncomputable def flatten : CheckedExpr noPrimitives .collections := by_elab emit "Flatten"
private noncomputable def flattenPower : CheckedExpr noPrimitives .collections := by_elab emit "FlattenPower"
private noncomputable def flat : CheckedExpr noPrimitives .collections := by_elab emit "Flat"
private noncomputable def nested : CheckedExpr noPrimitives .collections := by_elab emit "Nested"
private noncomputable def emptyInter : CheckedExpr noPrimitives .collections := by_elab emit "EmptyInter"
private noncomputable def emptyDiff : CheckedExpr noPrimitives .collections := by_elab emit "EmptyDiff"
private noncomputable def emptyIncluded : CheckedExpr noPrimitives .collections := by_elab emit "EmptyIncluded"
private noncomputable def emptyExcluded : CheckedExpr noPrimitives .collections := by_elab emit "EmptyExcluded"
private noncomputable def emptyPower : CheckedExpr noPrimitives .collections := by_elab emit "EmptyPower"
private noncomputable def emptyUnion : CheckedExpr noPrimitives .collections := by_elab emit "EmptyUnion"
private noncomputable def emptyProduct : CheckedExpr noPrimitives .collections := by_elab emit "EmptyProduct"
private noncomputable def stateInter : CheckedExpr noPrimitives .collections := by_elab emit "StateInter" .state
private noncomputable def step : CheckedAction noPrimitives := by_elab emit "Step" .action
private noncomputable def unicodeInter : CheckedExpr noPrimitives .collections := by_elab emit "Intersection" .constant unicode
private noncomputable def unicodeSubset : CheckedExpr noPrimitives .collections := by_elab emit "Included" .constant unicode
private noncomputable def unicodeProduct : CheckedExpr noPrimitives .collections := by_elab emit "Flat" .constant unicode

universe u

variable (policy : Policy.{u}) (invalid : CollectionPolicy.{u})

private def external : ExternalInterpretation Value.{u} noPrimitives :=
  fun _ _ h => nomatch h

private def sId : BindingId := .declared ⟨"sets", [.unit 0, .member 0]⟩
private def tId : BindingId := .declared ⟨"sets", [.unit 0, .member 1]⟩
private def uId : BindingId := .declared ⟨"sets", [.unit 0, .member 2]⟩
private def vId : BindingId := .declared ⟨"sets", [.unit 1, .member 0]⟩

private abbrev s (ρ : Valuation Value.{u}) := ρ.rigid sId
private abbrev t (ρ : Valuation Value.{u}) := ρ.rigid tId
private abbrev third (ρ : Valuation Value.{u}) := ρ.rigid uId

private noncomputable def evaluate (expr : CheckedExpr noPrimitives .collections)
    (ρ : Valuation Value.{u}) : Value.{u} :=
  expr.eval (policy.collectionOperations invalid) policy.booleans external ρ

variable (ρ : Valuation Value.{u})

private theorem ofProp_true_iff (p : Prop) : Value.ofProp.{u} p = .boolean true ↔ p :=
  Value.isTrue_ofProp p

private theorem ofProp_false_iff (p : Prop) : Value.ofProp.{u} p = .boolean false ↔ ¬ p := by
  rw [Value.ofProp, Value.boolean_injective.eq_iff]
  exact decide_eq_false_iff_not

private theorem intersection_value (S T : SetData.{u}) (hs : s ρ = .set S) (ht : t ρ = .set T) :
    evaluate policy invalid intersection ρ = .set (S.inter T) := by
  change (policy.collectionOperations invalid).setInter (s ρ) (t ρ) = _
  rw [hs, ht, Policy.setInter_set]

private theorem difference_value (S T : SetData.{u}) (hs : s ρ = .set S) (ht : t ρ = .set T) :
    evaluate policy invalid difference ρ = .set (S.diff T) := by
  change (policy.collectionOperations invalid).setDiff (s ρ) (t ρ) = _
  rw [hs, ht, Policy.setDiff_set]

private theorem membership (S T : SetData.{u}) (hs : s ρ = .set S) (ht : t ρ = .set T)
    (x : Value.{u}) :
    (x.mem (evaluate policy invalid intersection ρ) ↔ S.mem x ∧ T.mem x) ∧
    (x.mem (evaluate policy invalid difference ρ) ↔ S.mem x ∧ ¬ T.mem x) := by
  simp [intersection_value policy invalid ρ S T hs ht, difference_value policy invalid ρ S T hs ht]

private theorem subset_boolean (S T : SetData.{u}) (hs : s ρ = .set S) (ht : t ρ = .set T) :
    (evaluate policy invalid included ρ = .boolean true ↔ ∀ x, S.mem x → T.mem x) ∧
    (evaluate policy invalid included ρ = .boolean false ↔ ∃ x, S.mem x ∧ ¬ T.mem x) := by
  classical
  change ((policy.collectionOperations invalid).subsetEq (s ρ) (t ρ) = _ ↔ _) ∧
    ((policy.collectionOperations invalid).subsetEq (s ρ) (t ρ) = _ ↔ _)
  simp [hs, ht, ofProp_true_iff, ofProp_false_iff, SetData.subset, not_forall]

private theorem powerset_membership (S : SetData.{u}) (hs : s ρ = .set S) (x : Value.{u}) :
    x.mem (evaluate policy invalid power ρ) ↔ ∃ T : SetData.{u}, Value.set T = x ∧ T.subset S := by
  change x.mem ((policy.collectionOperations invalid).powerset (s ρ)) ↔ _
  rw [hs, Policy.powerset_set, Value.mem_set, SetData.mem_powerset]

private theorem malformed_binary (h : (s ρ).asSet = none ∨ (t ρ).asSet = none) :
    evaluate policy invalid intersection ρ = invalid (.setInter (s ρ) (t ρ)) ∧
    evaluate policy invalid difference ρ = invalid (.setDiff (s ρ) (t ρ)) ∧
    evaluate policy invalid included ρ = invalid (.subsetEq (s ρ) (t ρ)) :=
  ⟨Policy.setInter_of_asSet_none policy invalid h, Policy.setDiff_of_asSet_none policy invalid h,
    Policy.subsetEq_of_asSet_none policy invalid h⟩

private theorem malformed_power (h : (s ρ).asSet = none) :
    evaluate policy invalid power ρ = invalid (.powerset (s ρ)) :=
  Policy.powerset_of_asSet_none policy invalid h

private theorem union_membership (S : SetData.{u}) (hs : s ρ = .set S)
    (sets : ∀ member, S.mem member → ∃ T, Value.set T = member) (x : Value.{u}) :
    x.mem (evaluate policy invalid flatten ρ) ↔ ∃ T : SetData.{u}, S.mem (.set T) ∧ T.mem x := by
  change x.mem ((policy.collectionOperations invalid).sUnion (s ρ)) ↔ _
  rw [hs, Policy.sUnion_set policy invalid _ S sets, Value.mem_set, SetData.mem_sUnion]

private theorem union_of_power (S : SetData.{u}) (hs : s ρ = .set S) :
    evaluate policy invalid flattenPower ρ = .set S := by
  change (policy.collectionOperations invalid).sUnion
    ((policy.collectionOperations invalid).powerset (s ρ)) = _
  rw [hs, Policy.powerset_set, Policy.sUnion_set policy invalid _ S.powerset]
  · apply congrArg Value.set
    apply SetData.ext
    intro x
    rw [SetData.mem_sUnion]
    exact ⟨fun ⟨T, hT, hx⟩ => SetData.mem_powerset_set.mp hT x hx,
      fun hx => ⟨S, SetData.mem_powerset_set.mpr (fun _ h => h), hx⟩⟩
  · intro member h
    obtain ⟨T, hT, _⟩ := SetData.mem_powerset.mp h
    exact ⟨T, hT⟩

private theorem product_values (S T U : SetData.{u})
    (hs : s ρ = .set S) (ht : t ρ = .set T) (hu : third ρ = .set U) :
    evaluate policy invalid flat ρ = .set (SetData.cartesian [S, T, U]) ∧
    evaluate policy invalid nested ρ = .set (SetData.cartesian [S, SetData.cartesian [T, U]]) := by
  have flatProduct := Value.cartesian_sets [S, T, U]
  have innerProduct := Value.cartesian_sets [T, U]
  have outerProduct := Value.cartesian_sets [S, SetData.cartesian [T, U]]
  simp only [List.map_cons, List.map_nil] at flatProduct innerProduct outerProduct
  let product := fun values => (Value.cartesian values).getD (invalid (.cartesian values))
  change product [s ρ, t ρ, third ρ] = _ ∧ product [s ρ, product [t ρ, third ρ]] = _
  rw [hs, ht, hu]
  simp [product, flatProduct, innerProduct, outerProduct]

private theorem product_keys (S T U : SetData.{u})
    (hs : s ρ = .set S) (ht : t ρ = .set T) (hu : third ρ = .set U) (a b c : Value.{u}) :
    let triple := Value.tuple [a, b, c]
    let pair := Value.tuple [a, Value.tuple [b, c]]
    (triple.mem (evaluate policy invalid flat ρ) ↔ S.mem a ∧ T.mem b ∧ U.mem c) ∧
    (pair.mem (evaluate policy invalid nested ρ) ↔ S.mem a ∧ T.mem b ∧ U.mem c) ∧
    ¬ pair.mem (evaluate policy invalid flat ρ) ∧ ¬ triple.mem (evaluate policy invalid nested ρ) := by
  have ⟨hFlat, hNested⟩ := product_values policy invalid ρ S T U hs ht hu
  simp [hFlat, hNested, SetData.mem_cartesian, Value.tuple, Value.function_injective.eq_iff,
    Graph.tuple_injective.eq_iff, List.forall₂_cons]

private theorem empty_operands (S U : SetData.{u}) (hs : s ρ = .set S) (hu : third ρ = .set U)
    (x : Value.{u}) :
    ¬ x.mem (evaluate policy invalid emptyInter ρ) ∧
    (x.mem (evaluate policy invalid emptyDiff ρ) ↔ S.mem x) ∧
    evaluate policy invalid emptyIncluded ρ = .boolean true ∧
    (evaluate policy invalid emptyExcluded ρ = .boolean false ↔ ∃ y, S.mem y) ∧
    (x.mem (evaluate policy invalid emptyPower ρ) ↔ x = .set .empty) ∧
    ¬ x.mem (evaluate policy invalid emptyUnion ρ) ∧
    ¬ x.mem (evaluate policy invalid emptyProduct ρ) := by
  classical
  have product := Value.cartesian_sets [S, .empty, U]
  simp only [List.map_cons, List.map_nil] at product
  have taggedEmpty : ∀ y : Value.{u}, ¬ SetData.empty.mem y := fun y => ZFSet.notMem_empty y.code
  have emptyUnionSets : ∀ member : Value.{u}, SetData.empty.mem member →
      ∃ T, Value.set T = member := fun _ h => (taggedEmpty _ h).elim
  have emptySubset (T : SetData.{u}) : T.subset .empty ↔ T = .empty := by
    refine ⟨fun h => SetData.ext fun y => ⟨h y, fun hy => (taggedEmpty _ hy).elim⟩, ?_⟩
    rintro rfl _ h
    exact h
  have emptyPowerLaw : SetData.empty.powerset.mem x ↔ x = Value.set .empty := by
    simp [SetData.mem_powerset, emptySubset, eq_comm]
  have emptyProductLaw : ¬ (SetData.cartesian [S, .empty, U]).mem x := by
    rw [SetData.mem_cartesian]
    rintro ⟨_, h, _⟩
    cases h with
    | cons _ tail =>
      cases tail with
      | cons inEmpty _ => exact taggedEmpty _ inEmpty
  let ops := policy.collectionOperations invalid
  let empty := Value.set SetData.empty
  change ¬ x.mem (ops.setInter (s ρ) empty) ∧
    (x.mem (ops.setDiff (s ρ) empty) ↔ _) ∧
    ops.subsetEq empty (s ρ) = _ ∧
    (ops.subsetEq (s ρ) empty = _ ↔ _) ∧
    (x.mem (ops.powerset empty) ↔ _) ∧
    ¬ x.mem (ops.sUnion empty) ∧
    ¬ x.mem ((Value.cartesian [s ρ, empty, third ρ]).getD (invalid (.cartesian [s ρ, empty, third ρ])))
  simp [ops, empty, hs, hu, Policy.sUnion_set policy invalid _ _ emptyUnionSets, taggedEmpty,
    ofProp_true_iff, ofProp_false_iff, SetData.mem_sUnion, emptyPowerLaw, emptyProductLaw,
    SetData.subset, not_forall, product]

private theorem aliases :
    unicodeInter.term = intersection.term ∧ unicodeSubset.term = included.term ∧
      unicodeProduct.term = flat.term :=
  ⟨rfl, rfl, rfl⟩

private theorem state_membership (S V : SetData.{u}) (hs : s ρ = .set S)
    (hv : ρ.flexible vId = .set V) (x : Value.{u}) :
    x.mem (evaluate policy invalid stateInter ρ) ↔ V.mem x ∧ S.mem x := by
  change x.mem ((policy.collectionOperations invalid).setInter (ρ.flexible vId) (s ρ)) ↔ _
  simp [hs, hv]

private theorem prime_endpoints (endpoints : Endpoints.EndpointValuation Value.{u})
    (S T Current Next : SetData.{u})
    (hs : endpoints.rigid sId = .set S) (ht : endpoints.rigid tId = .set T)
    (hv : endpoints.source vId = .set Current) (hv' : endpoints.target vId = .set Next) :
    step.eval (policy.collectionOperations invalid) policy.booleans external endpoints =
      Value.ofProp ((Next.diff S).powerset.subset (Current.inter T).powerset) := by
  let ops := policy.collectionOperations invalid
  change ops.subsetEq (ops.powerset (ops.setDiff (endpoints.target vId) (endpoints.rigid sId)))
    (ops.powerset (ops.setInter (endpoints.source vId) (endpoints.rigid tId))) = _
  simp [ops, hs, ht, hv, hv']

open Lean in
run_cmd do
  let declarations := [``membership, ``subset_boolean, ``powerset_membership, ``malformed_binary,
    ``malformed_power, ``union_membership, ``union_of_power, ``product_keys, ``empty_operands,
    ``aliases, ``state_membership, ``prime_endpoints, ``SetData.mem_powerset_set]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Set algebra, UNION, Cartesian grouping, endpoint equations and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.CollectionSetAlgebra
