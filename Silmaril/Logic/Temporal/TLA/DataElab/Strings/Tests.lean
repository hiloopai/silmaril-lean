module

import all Silmaril.Logic.Temporal.TLA.DataElab.Strings.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Strings.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Strings.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

/-! Parsed `StringsSource` evidence for the `STRING = Seq(Char)` bridge.
`scripts/tla-strings/check.py --reference` compares the same fixture with
pinned SANY and TLC. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.StringsSource

open Resolution Data.Tagged Strings

private abbrev STerm := Term Strings.signature .collections

private meta abbrev root : ModuleId := "fixture/StringsSource"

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

private def resolveFixture (source : Surface.Module) : TermElabM Checked :=
  ofExcept ((Strings.resolve [(root, .parsed source [])] root).mapError reprStr)

private def fixture : TermElabM Checked := do
  resolveFixture (← parse (include_str "Fixtures/StringsSource.tla"))

private def idOf (checked : Checked) (name : String) : TermElabM BindingId := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  return binding.id

private def lower (checked : Checked) (name : String) : TermElabM STerm := do
  let result ← ofExcept ((checked.lowerState 48 (← idOf checked name)).mapError reprStr)
  return result.term

private partial def quoteTerm (term : STerm) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``Strings.signature)
    (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .string _ value => return node ``Term.string #[enabled, toExpr value]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .external id 0 _ [] =>
    unless id == stringId do throwError "unexpected external {reprStr id}"
    return mkConst ``stringSet
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  quoteTerm (← lower (← fixture) name)

/-- The decoded value of an admitted literal definition. -/
private def emitLiteral (name : String) : TermElabM Lean.Expr := do
  let checked ← fixture
  let literal ← ofExcept ((checked.literal Repertoire.bookAscii 48 (← idOf checked name)).mapError reprStr)
  return toExpr literal.value

private def expectLexical (text : String) (message : String) : TermElabM Unit := do
  match Surface.Parser.parseModule text with
  | .error diagnostic =>
    unless diagnostic.kind == .lexical && diagnostic.message == message do
      throwError "unexpected diagnostic for {text}: {reprStr diagnostic}"
  | .ok _ => throwError "accepted {text}"

-- Admission, repertoire, escape and profile controls.
run_cmd Elab.Command.liftTermElabM do
  let checked ← fixture
  let admit : String → TermElabM (Except Strings.Diagnostic (Literal Repertoire.bookAscii)) :=
    fun name => do return checked.literal Repertoire.bookAscii 48 (← idOf checked name)
  for (name, value) in [("Escaped", "a\"b\\c\td\ne\x0cf\rg"), ("Empty", ""), ("Spaced", "x y"),
      ("RawTab", "x\ty")] do
    let .ok literal ← admit name | throwError "{name} was not admitted"
    unless literal.value == value do throwError "{name} decoded to {reprStr literal.value}"
  let outsideId ← idOf checked "Outside"
  let .error (.outsideRepertoire reported 2 '!') ← admit "Outside"
    | throwError "Outside was admitted or misreported"
  if reported != outsideId then throwError "Outside reported the wrong definition"
  let .error (.outsideRepertoire _ 0 'é') ← admit "Wide" | throwError "Wide was admitted or misreported"
  let .error (.notLiteral _) ← admit "Unequal" | throwError "a comparison was admitted as a literal"
  -- Escapes outside \" \\ \t \n \f \r, and a raw line break, fail in the lexer.
  for escape in ["\\q", "\\b", "\\'", "\\u0041"] do
    expectLexical ("---- MODULE Bad ----\nP == \"a" ++ escape ++ "\"\n====") "invalid string escape"
  expectLexical "---- MODULE Bad ----\nP == \"a\nb\"\n====" "unterminated string literal"
  -- Field selection and a string-literal key lower to the same key term.
  let .eq false (.index _ _ fieldKey) (.index _ _ literalKey) ← lower checked "FieldKey"
    | throwError "unexpected field-key term"
  unless reprStr fieldKey == reprStr literalKey && reprStr literalKey == reprStr (Term.string (signature := Strings.signature) rfl "ab") do
    throwError "field and literal keys differ"
  -- Every other profile keeps STRING unsupported.
  let core := Endpoints.lowerState checked.registry [] (fun _ => none) 48 (← idOf checked "AllStrings")
  let .error (.lowering ⟨_, .unsupportedBuiltin (.builtin (.ident "STRING"))⟩) := core
    | throwError "the core profile lowered STRING: {reprStr (core.map (·.term))}"
  -- A caller cannot redeclare the builtin.
  let shadow ← parse "---- MODULE Shadow ----\nSTRING == {}\nP == \"a\" \\in STRING\n===="
  let .error ⟨_, .conflictingName (.ident "STRING") (.builtin (.ident "STRING"))⟩ :=
      Strings.resolve [(root, .parsed shadow [])] root
    | throwError "a caller redeclared STRING"
  logInfo "String admission, repertoire, escape, field-key and profile controls passed"

end

private def escapedValue : String := by_elab emitLiteral "Escaped"
private def emptyValue : String := by_elab emitLiteral "Empty"
private def spacedValue : String := by_elab emitLiteral "Spaced"
private def rawTabValue : String := by_elab emitLiteral "RawTab"
private def escapedIn : STerm := by_elab emit "EscapedIn"
private def emptyIn : STerm := by_elab emit "EmptyIn"
private def rawTabEscape : STerm := by_elab emit "RawTabEscape"
private def unequal : STerm := by_elab emit "Unequal"
private def caseUnequal : STerm := by_elab emit "CaseUnequal"
private def emptyUnequal : STerm := by_elab emit "EmptyUnequal"
private def quoteUnequal : STerm := by_elab emit "QuoteUnequal"
private def outsideIn : STerm := by_elab emit "OutsideIn"
private def wideIn : STerm := by_elab emit "WideIn"
private def emptyTuple : STerm := by_elab emit "EmptyTuple"
private def integerTuple : STerm := by_elab emit "IntegerTuple"
private def tupleIn : STerm := by_elab emit "TupleIn"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u}) (w : Nat → Value.{u})

private noncomputable abbrev ev (term : Expr) : Value.{u} :=
  Strings.eval policy collection Repertoire.bookAscii valuation term w

private theorem decoded :
    escapedValue = "a\"b\\c\td\ne\x0cf\rg" ∧ escapedValue.length = 13 ∧ emptyValue = "" ∧
      spacedValue = "x y" ∧ rawTabValue = "x\ty" := by
  decide

/-- Parsed escaped, empty, spaced and raw-tab literals are members of `Seq(Char)`. -/
private theorem literals_mem :
    ∀ s ∈ [escapedValue, emptyValue, spacedValue, rawTabValue],
      (SetData.strings Repertoire.bookAscii).mem (Value.string.{u} s) := by
  intro s hs
  rw [SetData.string_mem_strings_iff_firstOutside]
  revert s
  decide

private theorem holds {p : Prop} (h : p) : policy.booleans.ofProp p = .boolean true := by
  simp [Tagged.Policy.booleans, Booleans.ofProp, h]

private theorem fails {p : Prop} (h : ¬ p) : policy.booleans.ofProp p = .boolean false := by
  simp [Tagged.Policy.booleans, Booleans.ofProp, h]

private theorem ne_of_list {s t : String} (h : s.toList ≠ t.toList) :
    Value.string.{u} s ≠ Value.string t :=
  fun e => h (congrArg String.toList (Value.string_injective e))

/-- The lowered terms of the parsed definitions: literals stay decoded
strings, and `STRING` is the external `stringSet`. -/
private theorem lowered :
    escapedIn = .mem false (.string rfl "a\"b\\c\td\ne\x0cf\rg") stringSet ∧
      emptyIn = .mem false (.string rfl "") stringSet ∧
      rawTabEscape = .eq false (.string rfl "x\ty") (.string rfl "x\ty") ∧
      unequal = .eq true (.string rfl "ab") (.string rfl "a\tb") ∧
      caseUnequal = .eq true (.string rfl "Ab") (.string rfl "ab") ∧
      emptyUnequal = .eq true (.string rfl "a\"b\\c\td\ne\x0cf\rg") (.string rfl "") ∧
      quoteUnequal = .eq true (.string rfl "\"") (.string rfl "\\") ∧
      outsideIn = .mem false (.string rfl "Hi!") stringSet ∧
      wideIn = .mem false (.string rfl "é") stringSet ∧
      emptyTuple = .eq false (.string rfl "") (.tuple rfl []) ∧
      integerTuple = .eq true (.string rfl "ab") (.tuple rfl [.numeral 1, .numeral 2]) ∧
      tupleIn = .mem false (.tuple rfl []) stringSet :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ev_string_eq (s t : String) :
    ev policy collection valuation w (.eq false (.string rfl s) (.string rfl t)) =
      policy.booleans.ofProp (Value.string.{u} s = Value.string t) :=
  rfl

private theorem ev_string_ne (s t : String) :
    ev policy collection valuation w (.eq true (.string rfl s) (.string rfl t)) =
      policy.booleans.ofProp (¬ Value.string.{u} s = Value.string t) :=
  rfl

private theorem ev_string_mem (s : String) :
    ev policy collection valuation w (.mem false (.string rfl s) stringSet) =
      policy.booleans.ofProp ((Value.string.{u} s).mem (.set (SetData.strings Repertoire.bookAscii))) :=
  rfl

/-- `STRING` membership of the parsed escaped and empty literals. -/
private theorem memberships :
    ev policy collection valuation w escapedIn = .boolean true ∧
      ev policy collection valuation w emptyIn = .boolean true := by
  rw [lowered.1, lowered.2.1, ev_string_mem, ev_string_mem]
  exact ⟨holds policy (Value.mem_set.mpr (SetData.string_mem_strings_iff_firstOutside.mpr (by decide))),
    holds policy (Value.mem_set.mpr (SetData.string_mem_strings_iff_firstOutside.mpr (by decide)))⟩

/-- Escaped and raw tabs agree, and distinct decoded strings are unequal. -/
private theorem equalities :
    ev policy collection valuation w rawTabEscape = .boolean true ∧
      ev policy collection valuation w unequal = .boolean true ∧
      ev policy collection valuation w caseUnequal = .boolean true ∧
      ev policy collection valuation w emptyUnequal = .boolean true ∧
      ev policy collection valuation w quoteUnequal = .boolean true := by
  obtain ⟨-, -, h₁, h₂, h₃, h₄, h₅, -⟩ := lowered
  rw [h₁, h₂, h₃, h₄, h₅, ev_string_eq, ev_string_ne, ev_string_ne, ev_string_ne, ev_string_ne]
  exact ⟨holds policy rfl, holds policy (ne_of_list (by decide)),
    holds policy (ne_of_list (by decide)), holds policy (ne_of_list (by decide)),
    holds policy (ne_of_list (by decide))⟩

/-- `!` and `é` parse and lower, but are outside the book's repertoire. Pinned
TLC's `STRING` contains them. -/
private theorem repertoire_controls :
    ev policy collection valuation w outsideIn = .boolean false ∧
      ev policy collection valuation w wideIn = .boolean false := by
  obtain ⟨-, -, -, -, -, -, -, h₁, h₂, -⟩ := lowered
  rw [h₁, h₂, ev_string_mem, ev_string_mem]
  refine ⟨fails policy fun h => ?_, fails policy fun h => ?_⟩ <;>
  · have := SetData.string_mem_strings_iff_firstOutside.mp (Value.mem_set.mp h)
    revert this
    decide

/-- Strings are tuples here, so these compare and decide. Pinned TLC raises
errors instead: its strings are a separate kind. -/
private theorem representation :
    ev policy collection valuation w emptyTuple = .boolean true ∧
      ev policy collection valuation w integerTuple = .boolean true ∧
      ev policy collection valuation w tupleIn = .boolean true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h₁, h₂, h₃⟩ := lowered
  rw [h₁, h₂, h₃]
  refine ⟨?_, ?_, ?_⟩
  · change policy.booleans.ofProp (Value.string.{u} "" = Value.tuple []) = _
    exact holds policy Value.string_empty
  · change policy.booleans.ofProp
      (¬ Value.string.{u} "ab" = Value.tuple [Value.integer 1, Value.integer 2]) = _
    refine holds policy fun h => ?_
    have := (Value.string_eq_integer_tuple_iff (ns := [1, 2])).mp h
    exact absurd this.2 (by simp)
  · change policy.booleans.ofProp
      ((Value.tuple.{u} []).mem (.set (SetData.strings Repertoire.bookAscii))) = _
    refine holds policy ?_
    rw [Value.mem_set, ← Value.string_empty]
    exact SetData.empty_string_mem_strings _

open Lean in
run_cmd do
  let declarations := [``decoded, ``literals_mem, ``lowered, ``memberships, ``equalities,
    ``repertoire_controls, ``representation, ``Strings.Literal.eval_eq, ``Strings.Literal.eval_mem,
    ``Strings.eval_string, ``Strings.eval_STRING, ``SetData.mem_strings, ``SetData.string_mem_strings,
    ``SetData.string_mem_strings_iff_firstOutside, ``SetData.mem_characters,
    ``Value.string_eq_integer_tuple_iff, ``Value.len_string, ``Repertoire.firstOutside_eq_some,
    ``Repertoire.bookAscii_length, ``Repertoire.bookAscii_nodup]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "String source equations, bridge laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.StringsSource
