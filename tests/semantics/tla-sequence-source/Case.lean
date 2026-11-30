module

public import Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.Case

open Resolution DataElab Data.Tagged

private abbrev Expr := Term Sequences.signature .collections
private meta abbrev caseRoot : ModuleId := "fixture/CaseValues"
private meta abbrev popRoot : ModuleId := "fixture/Pop"
private meta abbrev q : BindingId := .declared ⟨popRoot, [.unit 0, .member 0]⟩
private meta abbrev x : BindingId := .declared ⟨caseRoot, [.unit 0, .member 0]⟩
private meta abbrev y : BindingId := .declared ⟨caseRoot, [.unit 0, .member 1]⟩

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def read (name : String) : TermElabM Surface.Module := do
  let some directory ← IO.getEnv "SILMARIL_TLA_SEQUENCE_FIXTURES"
    | throwError "stage the pinned modules with tla-sequence-source/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_SEQUENCE_REVISION") == some Sequences.revision do
    throwError "unexpected TLA+ revision"
  let source ← parse (← IO.FS.readFile (System.FilePath.mk directory / (name ++ ".tla")))
  unless source.name == name do throwError "expected module {name}"
  return source

private def resolveFixture (inputs : Registry) (root : ModuleId) : TermElabM CheckedRegistry :=
  ofExcept ((resolveWith .namedFunctionInstanceSyntax inputs root).mapError reprStr)

private def id (root : ModuleId) (unit : Nat) : BindingId := .declared ⟨root, [.unit unit]⟩

private def caseTerm (unit : Nat) : TermElabM Expr := do
  let source ← parse r"
---- MODULE CaseValues ----
VARIABLES x, y
Overlap == CASE TRUE -> 1 [] FALSE -> 9 [] TRUE -> 2 [] OTHER -> 3
Default == CASE FALSE -> 1 [] FALSE -> 2 [] OTHER -> 3
Unspecified == CASE FALSE -> 1
Invalid == CASE TRUE -> 1 [] 0 -> 2 [] OTHER -> 3
Shift == CASE (x' = TRUE) -> y' [] OTHER -> y
Whole == (CASE (x = TRUE) -> y [] OTHER -> 0)'
OtherShift == CASE FALSE -> x [] OTHER -> y'
====
"
  let registry ← resolveFixture [(caseRoot, .parsed source [])] caseRoot
  let selected := id caseRoot unit
  if unit < 5 then
    let state ← ofExcept ((Collections.lowerState registry [] Sequences.signature 48 selected).mapError reprStr)
    return state.term
  let action ← ofExcept ((Collections.lowerAction registry [] Sequences.signature 48 selected).mapError reprStr)
  return action.expression.term

private def standardImports : ImportMap := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]

private def sequenceSource : TermElabM (ModuleId × ModuleInput) := do
  return (Sequences.sequencesId, .parsed (← read "Sequences") standardImports)

private def tailSite : Site := ⟨Sequences.sequencesId, [.unit 6]⟩

-- Select MemQWr in the complete pinned graph with both standard modules parsed.
run_cmd Elab.Command.liftTermElabM do
  let cache ← read "WriteThroughCache"
  let names := ["MemoryInterface", "InternalMemory", "Memory"]
  let imports := standardImports ++ names.map (fun name => (name, name))
  let dependencies ← names.mapM fun name => do return (name, ModuleInput.parsed (← read name) imports)
  let root := "WriteThroughCache"
  let registry ← resolveFixture ([(root, .parsed cache imports),
    (Sequences.naturalsId, .parsed (← read "Naturals") []), ← sequenceSource] ++ dependencies) root
  let some checked := registry.moduleAt root | throwError "missing WriteThroughCache"
  unless registry.modules.length == 6 &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throwError "expected all six original modules"
  let some memQWr := checked.bindingAt (.ident "MemQWr") | throwError "missing MemQWr"
  unless memQWr.id == id root 13 && checked.references.any (fun (path, ref) =>
      path.take 2 == [.unit 13, .body] && ref.target == .declared tailSite) do
    throwError "expected a resolved call to pinned Sequences.Tail within MemQWr"
  let action ← ofExcept ((Collections.lowerAction registry [] Sequences.signature 96 memQWr.id).mapError reprStr)
  let queue := BindingId.declared ⟨root, [.unit 0, .member 4]⟩
  let .junction .conjunction clauses := action.expression.term
    | throwError "unexpected lowered MemQWr: {reprStr action.expression.term}"
  unless clauses.any (fun
      | .eq false (.prime _ (.flexible output))
          (.cases [(.eq true (.flexible input) (.tuple _ []), .function _ home _ _ _ _)] none) =>
        output == queue && input == queue && home == ((tailSite.child .body).child (.arm 0)).child (.operand 1)
      | _ => false) do
    throwError "expected memQ' = the expanded Tail(memQ) in MemQWr, got {reprStr clauses}"
  logInfo "Pinned WriteThroughCache.MemQWr lowers through the original Sequences.Tail CASE"

-- Keep the Sequences definitions and link them to the interpreted Naturals
-- signature through EXTENDS. The existing INSTANCE profile requires a parsed source.
private def tailTerm : TermElabM Expr := do
  let pop ← parse r"
---- MODULE Pop ----
EXTENDS Sequences
VARIABLE q
Pop == q' = Tail(q)
====
"
  let source ← read "Sequences"
  let .instantiation .local inst :: definitions := source.units
    | throwError "expected the original LOCAL INSTANCE in Sequences"
  unless inst.moduleName == "Naturals" && inst.substitutions.isEmpty && source.extendsModules.isEmpty do
    throwError "unexpected Sequences import"
  let interpreted := { source with extendsModules := ["Naturals"], units := definitions }
  let numerics := Sequences.inputs.filter (fun (name, _) => name == Sequences.naturalsId)
  let registry ← resolveFixture ([(popRoot, .parsed pop standardImports),
    (Sequences.sequencesId, .parsed interpreted standardImports)] ++ numerics) popRoot
  let levels := Sequences.levels.filter fun (binding, _) => match binding with
    | .declared site => site.moduleId == Sequences.naturalsId
    | _ => false
  let action ← ofExcept ((Collections.lowerAction registry levels Sequences.signature 96
    (id popRoot 1)).mapError reprStr)
  let .eq false (.prime _ (.flexible updated)) (result@(.cases _ none)) := action.expression.term
    | throwError "unexpected expanded Pop: {reprStr action.expression.term}"
  unless updated == q do throwError "unexpected Pop coordinate"
  return result

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Expr) : TermElabM Lean.Expr := do
  let signature := mkConst ``Sequences.signature
  let ctor := fun name => mkApp2 (mkConst name) signature (mkConst ``Fragment.collections)
  let type := ctor ``DataElab.Term
  let node := fun name args => mkAppN (ctor name) args
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  let opt := fun value => match value with
    | none => pure (mkApp (mkConst ``Option.none [0]) type)
    | some t => return mkApp2 (mkConst ``Option.some [0]) type (← quoteTerm t)
  match term with
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .prime site arg => return node ``Term.prime #[toExpr site, ← quoteTerm arg]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .eq negated l r => return node ``Term.eq #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .cases arms other =>
    let pair ← Meta.mkAppM ``Prod #[type, type]
    let arms ← arms.mapM fun (guard, result) => do
      Meta.mkAppM ``Prod.mk #[← quoteTerm guard, ← quoteTerm result]
    return node ``Term.cases #[← Meta.mkListLit pair arms, ← opt other]
  | .choose slot bound body => return node ``Term.choose #[toExpr slot, ← opt bound, ← quoteTerm body]
  | .function _ site binder slot domain body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm domain, ← quoteTerm body]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ graph key => return node ``Term.index #[enabled, ← quoteTerm graph, ← quoteTerm key]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← Meta.mkListLit type (← args.mapM quoteTerm)]
  | .external id arity _ args =>
    let .declared ⟨moduleId, [.member index]⟩ := id | throwError "unexpected external {reprStr id}"
    unless moduleId == Sequences.naturalsId do throwError "unexpected external {reprStr id}"
    let key ← Elab.Term.elabTerm
      (← `(BindingId.declared ⟨Sequences.naturalsId, [Step.member $(quote index)]⟩)) none
    let expected ← Meta.mkEq (mkApp signature key) (toExpr (some arity))
    let admitted ← Meta.mkAuxTheorem expected (← Meta.mkEqRefl (toExpr (some arity)))
    return node ``Term.external #[key, toExpr arity, admitted, ← Meta.mkListLit type (← args.mapM quoteTerm)]
  | other => throwError "unexpected lowered term {reprStr other}"

end

private def overlap : Expr := by_elab quoteTerm (← caseTerm 1)
private def fallback : Expr := by_elab quoteTerm (← caseTerm 2)
private def unspecified : Expr := by_elab quoteTerm (← caseTerm 3)
private def invalid : Expr := by_elab quoteTerm (← caseTerm 4)
private def shift : Expr := by_elab quoteTerm (← caseTerm 5)
private def whole : Expr := by_elab quoteTerm (← caseTerm 6)
private def otherShift : Expr := by_elab quoteTerm (← caseTerm 7)
private def tail : Expr := by_elab quoteTerm (← tailTerm)

universe u

private noncomputable def eval (t : Expr) (policy : Tagged.Policy.{u})
    (bad : Tagged.CollectionPolicy.{u}) (seq : SequencePolicy.{u})
    (ends : Endpoints.EndpointValuation Value.{u}) : Value.{u} :=
  t.eval (policy.collectionOperations bad) policy.booleans (Sequences.external policy seq)
    ⟨ends.rigid, ends.source⟩ (fun _ => .set .empty) ends.target

variable (policy : Tagged.Policy.{u}) (bad : Tagged.CollectionPolicy.{u})
  (seq : SequencePolicy.{u}) (ends : Endpoints.EndpointValuation Value.{u})

theorem parsed_overlap :
    eval overlap policy bad seq ends =
      policy.choice.choose (fun v => v = .integer 1 ∨ v = .integer 2) := by
  change policy.booleans.evalCase policy.choice
    [(.boolean true, .integer 1), (.boolean false, .integer 9), (.boolean true, .integer 2)]
    (some (.integer 3)) = _
  rw [Booleans.evalCase_eq_choose policy.booleans policy.choice]
  · congr 1
    funext v
    apply propext
    simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]
  · simp [Booleans.IsBoolean, Tagged.Policy.booleans]
  · exact ⟨.integer 2, by simp [Tagged.Policy.booleans]⟩

theorem parsed_other : eval fallback policy bad seq ends = .integer 3 := by
  change policy.booleans.evalCase policy.choice
    [(.boolean false, .integer 1), (.boolean false, .integer 2)] (some (.integer 3)) = _
  rw [Booleans.evalCase_no_true policy.booleans policy.choice]
  · rfl
  · simp [Booleans.IsBoolean, Tagged.Policy.booleans]
  · simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]

theorem parsed_unspecified : eval unspecified policy bad seq ends = policy.choice.noWitness := by
  change policy.booleans.evalCase policy.choice [(.boolean false, .integer 1)] none = _
  rw [Booleans.evalCase_no_true policy.booleans policy.choice]
  · rfl
  · simp [Booleans.IsBoolean, Tagged.Policy.booleans]
  · simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]

theorem parsed_invalid : eval invalid policy bad seq ends =
    policy.invalidBoolean .caseGuards [.boolean true, .integer 0] := by
  change policy.booleans.evalCase policy.choice
    [(.boolean true, .integer 1), (.integer 0, .integer 2)] (some (.integer 3)) = _
  rw [Booleans.evalCase_invalid policy.booleans policy.choice]
  · rfl
  · simp [Booleans.IsBoolean, Tagged.Policy.booleans, Value.integer_ne_boolean]

private theorem evalCase_single_ofProp (p : Prop) [Decidable p] (yes : Value.{u}) (other : Option Value.{u}) :
    policy.booleans.evalCase policy.choice [(policy.booleans.ofProp p, yes)] other =
      if p then yes else other.getD policy.choice.noWitness := by
  classical
  by_cases h : p
  · simp only [h, ite_true, Booleans.ofProp_true]
    exact policy.booleans.evalCase_single_true policy.choice yes other
  · simp only [h, ite_false, Booleans.ofProp_false]
    apply policy.booleans.evalCase_no_true policy.choice
    · simp [Booleans.IsBoolean]
    · simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]

theorem parsed_shift (h : ends.target x = .boolean true) :
    eval shift policy bad seq ends = ends.target y := by
  classical
  change policy.booleans.evalCase policy.choice
    [(policy.booleans.ofProp (ends.target x = .boolean true), ends.target y)] (some (ends.source y)) = _
  rw [evalCase_single_ofProp, ite_eq_left h]

theorem parsed_whole (h : ends.target x = .boolean true) :
    eval whole policy bad seq ends = ends.target y := by
  classical
  change policy.booleans.evalCase policy.choice
    [(policy.booleans.ofProp (ends.target x = .boolean true), ends.target y)] (some (.integer 0)) = _
  rw [evalCase_single_ofProp, ite_eq_left h]

theorem parsed_otherShift : eval otherShift policy bad seq ends = ends.target y := by
  change policy.booleans.evalCase policy.choice [(.boolean false, ends.source x)] (some (ends.target y)) = _
  rw [Booleans.evalCase_no_true policy.booleans policy.choice]
  · rfl
  · simp [Booleans.IsBoolean, Tagged.Policy.booleans]
  · simp [Tagged.Policy.booleans, Value.boolean_injective.eq_iff]


private noncomputable def sourceLength (s : Value.{u}) : Value.{u} :=
  policy.choice.choose (fun n => n.mem (.set SetData.naturals) ∧
    policy.booleans.holds (policy.booleans.ofProp
      (Value.domain policy.numeric s = Value.interval policy.numeric (.integer 1) n)))

private noncomputable def tailGraph (s : Value.{u}) : Value.{u} :=
  (policy.collectionOperations bad).function
    (Value.interval policy.numeric (.integer 1) (Value.sub policy.numeric (sourceLength policy s) (.integer 1)))
    (fun k => Value.apply policy.numeric s (Value.add policy.numeric k (.integer 1)))

open Classical in
theorem parsed_tail_eq :
    eval tail policy bad seq ends =
      if ends.source q ≠ Value.tuple [] then tailGraph policy bad (ends.source q) else policy.choice.noWitness := by
  have prim (index arity : Nat) (op : Tagged.NumericPrimitive)
      (found : Sequences.operatorAt (.declared ⟨Sequences.naturalsId, [.member index]⟩) = some (.inl op))
      (admitted : Sequences.signature (.declared ⟨Sequences.naturalsId, [.member index]⟩) = some arity)
      (args : List Value.{u}) := Sequences.external_apply policy seq found admitted args
  simp only [eval, tail, Term.eval, Term.evalCaseArms, Term.evalList, withWitness, Operations.base,
    ite_true, Bool.false_eq_true, ite_false]
  simp only [prim 0 0 .naturals rfl, prim 3 2 .interval rfl, prim 4 2 .sub rfl, prim 6 2 .add rfl,
    Sequences.numeric_apply,
    Tagged.Policy.naturals_apply, Tagged.Policy.interval_apply, Tagged.Policy.sub_apply, Tagged.Policy.add_apply]
  change policy.booleans.evalCase policy.choice
    [(policy.booleans.ofProp (ends.source q ≠ Value.tuple []), tailGraph policy bad (ends.source q))] none = _
  exact evalCase_single_ofProp policy _ _ none

theorem parsed_tail_empty (input : ends.source q = .tuple []) :
    eval tail policy bad seq ends = policy.choice.noWitness ∧
      (ends.source q).tail seq = seq .tail [ends.source q] := by
  rw [parsed_tail_eq, input]
  simp

theorem parsed_tail_nonsequence (input : (ends.source q).asSequence = none) :
    eval tail policy bad seq ends = tailGraph policy bad (ends.source q) ∧
      (ends.source q).tail seq = seq .tail [ends.source q] := by
  have distinct : ends.source q ≠ .tuple [] := by
    intro h
    simp [h] at input
  exact ⟨by rw [parsed_tail_eq, ite_eq_left distinct], Value.tail_nonsequence seq input⟩

private theorem sourceLength_cons (x : Value.{u}) (xs : List Value.{u}) :
    sourceLength policy (.tuple (x :: xs)) = .integer (x :: xs).length := by
  let length := (x :: xs).length
  let pred := fun n => n.mem (.set SetData.naturals) ∧ policy.booleans.holds (policy.booleans.ofProp
    (Value.domain policy.numeric (.tuple (x :: xs)) = Value.interval policy.numeric (.integer 1) n))
  have witness : pred (.integer length) := by
    exact ⟨Value.mem_set.mpr ((SetData.integer_mem_naturals _).mpr (Int.natCast_nonneg length)),
      (policy.booleans.holds_ofProp _).mpr (by simp [Value.tuple, length])⟩
  have selected : pred (sourceLength policy (.tuple (x :: xs))) :=
    policy.choice.witness ⟨_, witness⟩
  obtain ⟨memNat, domainEq⟩ := selected
  obtain ⟨n, hn⟩ := SetData.mem_naturals.mp (Value.mem_set.mp memNat)
  rw [← hn]
  have h := (Booleans.holds_ofProp _ _).mp domainEq
  rw [← hn, Value.interval_integer] at h
  have ranges : SetData.intRange 1 length = SetData.intRange 1 n := by
    apply Value.set_injective
    simpa [Value.tuple, length] using h
  have positive : 1 ≤ (length : Int) := by simp [length]; omega
  have upper : (length : Int) ≤ n := by
    have point := (SetData.integer_mem_intRange 1 length length).mpr ⟨positive, le_rfl⟩
    rw [ranges] at point
    exact ((SetData.integer_mem_intRange 1 n length).mp point).2
  have lower : (n : Int) ≤ length := by
    have point := (SetData.integer_mem_intRange 1 n n).mpr ⟨positive.trans upper, le_rfl⟩
    rw [← ranges] at point
    exact ((SetData.integer_mem_intRange 1 length n).mp point).2
  exact congrArg Value.integer (le_antisymm lower upper)

private theorem tailGraph_cons (x : Value.{u}) (xs : List Value.{u}) :
    tailGraph policy bad (.tuple (x :: xs)) = .tuple xs := by
  unfold tailGraph
  rw [sourceLength_cons, Value.sub_integer]
  have length : ((x :: xs).length : Int) - 1 = (xs.length : Int) := by simp
  rw [length, Value.interval_integer]
  simp only [Tagged.Policy.collectionOperations, Value.asSet_set]
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup (by simp)
  intro k hk
  rw [Graph.domain_ofFn] at hk
  obtain ⟨j, rfl, lo, hi⟩ := (SetData.mem_intRange 1 xs.length).mp hk
  let i := (j - 1).toNat
  have key : j = (i : Int) + 1 := by omega
  have idx : i < xs.length := by omega
  have idxNext : i + 1 < (x :: xs).length := by simpa using idx
  rw [Graph.lookup_ofFn hk, Value.add_integer]
  have readKey : j + 1 = ((↑((i + 1) + 1) : Int)) := by omega
  rw [readKey]
  have tailLookup := Graph.lookup_tuple xs idx
  have tailKey : ((↑(i + 1) : Int)) = j := by omega
  rw [tailKey] at tailLookup
  rw [tailLookup]
  congr 1
  exact Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple (x :: xs) idxNext))

/-- The source body agrees with the checked operator on any nonempty sequence
graph, including tuples of length one and arbitrary tagged element values. -/
theorem parsed_tail_agrees {x : Value.{u}} {xs : List Value.{u}}
    (input : (ends.source q).asSequence = some (x :: xs)) :
    eval tail policy bad seq ends = (ends.source q).tail seq := by
  have shape := Value.asSequence_eq_some.mp input
  have distinct : Value.tuple (x :: xs) ≠ Value.tuple [] :=
    fun h => (List.cons_ne_nil x xs) (Value.tuple_injective h)
  rw [parsed_tail_eq, ← shape, ite_eq_left distinct, tailGraph_cons, Value.tail_cons]

open Lean in
run_cmd do
  let declarations := [``Collections.lowerAction, ``Booleans.evalCase_eq_choose, ``Booleans.evalCase_mem,
    ``Booleans.evalCase_no_true, ``Booleans.evalCase_invalid, ``Booleans.evalCase_single_true,
    ``parsed_overlap, ``parsed_other, ``parsed_unspecified, ``parsed_invalid, ``parsed_shift,
    ``parsed_whole, ``parsed_otherShift, ``parsed_tail_eq, ``parsed_tail_empty,
    ``parsed_tail_nonsequence, ``parsed_tail_agrees]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} CASE and Tail declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.Case
