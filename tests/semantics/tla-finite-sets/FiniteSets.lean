module

import all Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

namespace Silmaril.Logic.Temporal.TLA.DataElab.FiniteSetsSource

open Resolution Data.Tagged FiniteSets

private abbrev Expr := Term signature .collections
private meta abbrev root : ModuleId := "fixture/FiniteSetsSource"

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards := do
  let some folder ← IO.getEnv "SILMARIL_TLA_FINITE_SETS_FIXTURES"
    | throwError "stage the pinned modules with tla-finite-sets/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_FINITE_SETS_REVISION") == some Sequences.revision do
    throwError "unexpected standard module revision"
  let read := fun name => do
    parse (← IO.FS.readFile (System.FilePath.mk folder / (name ++ ".tla")))
  return ⟨← read "Naturals", ← read "Sequences", ← read "FiniteSets"⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("FiniteSets", finiteSetsId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((FiniteSets.resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

private def lower (checked : Checked) (name : String) : TermElabM Expr := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let result ← ofExcept ((checked.lowerState 48 binding.id).mapError reprStr)
  return result.term

private partial def quoteTerm (term : Expr) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .not arg => return node ``Term.not #[← quoteTerm arg]
  | .enum args => return node ``Term.enum #[← terms args]
  | .external id arity _ args =>
    let key := toExpr id
    let proof ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[key, toExpr arity, proof, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← parse (include_str "FiniteSetsSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/FiniteSets"

private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE FiniteSets ----\nCardinality(S) == 7\nIsFiniteSet(S) == FALSE\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS FiniteSets\n" ++
    "OtherCount == Cardinality({})\nOtherFinite == IsFiniteSet({})\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("FiniteSets", decoyId)]
  for (index, op) in [(0, "OtherCount"), (1, "OtherFinite")] do
    let use := (checked.registry.moduleAt root).bind (·.referenceAt [.unit index, .body])
    unless use == some ⟨.declared ⟨decoyId, [.unit index]⟩, .application⟩ do
      throwError "unexpected origin for {op}: {reprStr use}"
  quoteTerm (← lower checked name)

private def emitDecoyNat : TermElabM Lean.Expr := do
  let source ← parse ("---- MODULE DecoyNat ----\nEXTENDS FiniteSets\n" ++
    "Nat == {}\nOut == IsFiniteSet(Nat)\n====")
  let checked ← resolveFixture source
  quoteTerm (← lower checked "Out")

run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let source ← parse (include_str "FiniteSetsSource.tla")
  let checked ← resolveFixture source
  let some finiteSets := checked.registry.moduleAt finiteSetsId | throwError "missing pinned FiniteSets"
  unless finiteSets.exports.map (fun b => (b.id, b.name, b.kind, b.slots)) ==
      [(isFiniteSetId, .ident "IsFiniteSet", .operator, [.expression]),
       (cardinalityId, .ident "Cardinality", .operator, [.expression])] do
    throwError "unexpected FiniteSets declarations, slots or LOCAL INSTANCE visibility"
  let uses := finiteSets.references.map (·.2.target)
  for id in [BindingId.declared ⟨Sequences.sequencesId, [.unit 1]⟩,
      .declared ⟨Sequences.sequencesId, [.unit 2]⟩,
      .declared ⟨Sequences.naturalsId, [.unit 1]⟩, .declared ⟨Sequences.naturalsId, [.unit 11]⟩] do
    unless uses.contains id do throwError "missing pinned use in FiniteSets: {reprStr id}"
  let .eq false (.external actualCard 1 _ [.enum [.numeral 1, .numeral 1, .numeral 2]]) (.numeral 2)
      ← lower checked "Duplicate" | throwError "unexpected duplicate-cardinality term"
  let .not (.external actualFinite 1 _ [.external actualNat 0 _ []])
      ← lower checked "Infinite" | throwError "unexpected infinite-set term"
  unless actualCard == cardinalityId && actualFinite == isFiniteSetId &&
      actualNat == .declared ⟨Sequences.naturalsId, [.unit 0]⟩ do
    throwError "unexpected standard operator identities"
  let .error ⟨_, .duplicateModuleId _⟩ := FiniteSets.resolve pinned
      [(root, .parsed source imports), (finiteSetsId, .signature "FiniteSets" [] [])] root
    | throwError "caller input replaced the reserved FiniteSets module"
  let foreign ← parse "---- MODULE Foreign ----\nEXTENDS FiniteSets\nCount == Cardinality({})\n===="
  let other ← resolveFixture foreign
    [(decoyId, .signature "FiniteSets" [] [.operator (.ident "Cardinality") [.expression]])]
    [("FiniteSets", decoyId)]
  let foreignId := BindingId.declared ⟨decoyId, [.member 0]⟩
  let foreignResult := other.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
  let .error (.levels ⟨_, .missingExternalSignature rejected⟩) := foreignResult
    | throwError "unexpected result for foreign signature: {reprStr (foreignResult.map (·.term))}"
  unless rejected == foreignId do throwError "unexpected rejected signature ID"
  let phantom ← parse "---- MODULE Phantom ----\nEXTENDS Naturals\nResult == 2 * 3\n===="
  let phantomChecked ← resolveFixture phantom
  let .error (.lowering ⟨_, .missingPrimitive stub⟩) :=
      phantomChecked.lowerState 48 (.declared ⟨root, [.unit 0]⟩)
    | throwError "unsupported numeric tool stub acquired a denotation"
  unless stub == .declared ⟨Sequences.naturalsId, [.unit 3]⟩ do
    throwError "unexpected rejected tool stub"
  logInfo "Pinned FiniteSets IDs, local imports, wrong-origin signatures and stub controls passed"

end

private def duplicate : Expr := by_elab emit "Duplicate"
private def empty : Expr := by_elab emit "Empty"
private def finite : Expr := by_elab emit "Finite"
private def infinite : Expr := by_elab emit "Infinite"
private def infiniteCardinality : Expr := by_elab emit "InfiniteCardinality"
private def nonSetFiniteness : Expr := by_elab emit "NonSetFiniteness"
private def nonSetCardinality : Expr := by_elab emit "NonSetCardinality"
private def decoyCardinality : Expr := by_elab emitDecoy "OtherCount"
private def decoyFinite : Expr := by_elab emitDecoy "OtherFinite"
private def decoyNat : Expr := by_elab emitDecoyNat

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : FiniteSetPolicy.{u}) (valuation : Valuation Value.{u})

private noncomputable def eval (term : Expr) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external policy invalid)
    valuation (fun _ => .set .empty)

private theorem duplicate_eval :
    eval policy collection invalid valuation duplicate = .boolean true := by
  change policy.booleans.ofProp (Value.cardinality invalid (.set (.enum [.integer 1, .integer 1, .integer 2])) =
    .integer 2) = _
  have h : (SetData.enum [Value.integer.{u} 1, .integer 1, .integer 2]).cardinality = some 2 := by
    rw [SetData.cardinality_enum]
    simp [List.toFinset_cons, Finset.card_insert_of_notMem, Value.integer_injective.eq_iff]
  rw [Value.cardinality_set invalid h]
  simp [Tagged.Policy.booleans, Booleans.ofProp]

private theorem empty_eval : eval policy collection invalid valuation empty = .boolean true := by
  change policy.booleans.ofProp (Value.cardinality invalid (.set .empty) = .integer 0) = _
  rw [Value.cardinality_set invalid SetData.cardinality_empty]
  simp [Tagged.Policy.booleans, Booleans.ofProp]

private theorem finite_eval : eval policy collection invalid valuation finite = .boolean true := by
  change Value.isFiniteSet invalid (.set (.enum [.integer 1, .integer 1, .integer 2])) = _
  simp [Value.ofProp, SetData.finite_enum]

private theorem infinite_eval : eval policy collection invalid valuation infinite = .boolean true := by
  classical
  let result := Value.isFiniteSet invalid (.set .naturals)
  change (if policy.booleans.IsBoolean result then policy.booleans.ofProp (¬ policy.booleans.holds result)
    else policy.booleans.invalid .negation [result]) = _
  have h : result = .boolean false := by
    simp [result, Value.ofProp, SetData.not_finite_naturals]
  rw [h]
  simp [Booleans.IsBoolean, Booleans.ofProp, Tagged.Policy.booleans, Value.isTrue,
    Value.boolean_injective.eq_iff]

private theorem fallbacks :
    eval policy collection invalid valuation infiniteCardinality = invalid .cardinality (.set .naturals) ∧
    eval policy collection invalid valuation nonSetFiniteness = invalid .isFiniteSet (.boolean true) ∧
    eval policy collection invalid valuation nonSetCardinality = invalid .cardinality (.boolean true) := by
  have noSet : (Value.boolean.{u} true).asSet = none := by simp
  exact ⟨Value.cardinality_infinite invalid SetData.not_finite_naturals,
    Value.isFiniteSet_nonset invalid noSet, Value.cardinality_nonset invalid noSet⟩

private theorem wrong_origins :
    eval policy collection invalid valuation decoyCardinality = .integer 7 ∧
    eval policy collection invalid valuation decoyFinite = .boolean false ∧
    eval policy collection invalid valuation decoyNat = .boolean true := by
  refine ⟨rfl, rfl, ?_⟩
  change Value.isFiniteSet invalid (.set (.enum [])) = _
  simp [Value.ofProp, SetData.finite_enum]

open Lean in
run_cmd do
  let declarations := [``duplicate_eval, ``empty_eval, ``finite_eval, ``infinite_eval, ``fallbacks,
    ``wrong_origins, ``SetData.finite_iff_enum, ``SetData.finite_enum, ``SetData.Finite.of_subset,
    ``SetData.Finite.union, ``SetData.Finite.diff, ``SetData.cardinality_of_finite,
    ``SetData.cardinality_of_infinite, ``SetData.cardinality_enum, ``SetData.cardinality_empty,
    ``SetData.cardinality_remove, ``SetData.cardinality_reference, ``SetData.not_finite_naturals,
    ``SetData.finite_iff_cover,
    ``Value.isFiniteSet_set, ``Value.isFiniteSet_nonset, ``Value.cardinality_set,
    ``Value.cardinality_infinite, ``Value.cardinality_nonset]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "FiniteSets source equations, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.FiniteSetsSource
