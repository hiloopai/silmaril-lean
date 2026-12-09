module

import all Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.StringSequences.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean
public meta import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Defs

/-! Parsed `StringSequencesSource` evidence: the pinned `Len`, `\o` and
`SubSeq` bodies on decoded string literals, with `STRING = Seq(Char)` over the
book's ASCII repertoire. `scripts/tla-strings/check.py --reference` compares
the same fixture with pinned SANY and TLC. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.StringSequencesSource

open Resolution Data.Tagged StringSequences
open Sequences.Slices (Standards bodySite concatUnit subSeqUnit)

private abbrev STerm := Term StringSequences.signature .collections

private meta abbrev root : ModuleId := "fixture/StringSequencesSource"

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Tagged.NumericPrimitive

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards :=
  return ⟨← parse (include_str "../Sequences/Slices/Fixtures/standard/Naturals.tla"),
    ← parse (include_str "../Sequences/Slices/Fixtures/standard/Sequences.tla")⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]

private def resolveSource (source : Surface.Module) : TermElabM Checked := do
  ofExcept ((resolve (← standards) [(root, .parsed source imports)] root).mapError reprStr)

private def fixture : TermElabM Checked := do
  resolveSource (← parse (include_str "Fixtures/StringSequencesSource.tla"))

private def idOf (checked : CheckedRegistry) (name : String) : TermElabM BindingId := do
  let some binding := (checked.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  return binding.id

private def lower (checked : Checked) (name : String) : TermElabM STerm := do
  let result ← ofExcept ((checked.lowerState 48 (← idOf checked.registry name)).mapError reprStr)
  return result.term

private partial def quoteTerm (term : STerm) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .string _ value => return node ``Term.string #[enabled, toExpr value]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .choose slot (some bound) body =>
    return node ``Term.choose #[toExpr slot, ← Meta.mkAppM ``Option.some #[← quoteTerm bound],
      ← quoteTerm body]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .record _ site fields =>
    let field ← fields.mapM fun (name, value) => do
      Meta.mkAppM ``Prod.mk #[toExpr name, ← quoteTerm value]
    let fieldType ← Meta.mkAppM ``Prod #[mkConst ``String, head ``Term]
    return node ``Term.record #[enabled, toExpr site, ← Meta.mkListLit fieldType field]
  | .external id arity _ args =>
    if id == Strings.stringId && arity == 0 && args.isEmpty then return mkConst ``stringSet
    let .declared ⟨moduleId, [.unit unit]⟩ := id | throwError "unexpected external {reprStr id}"
    let some op := Sequences.parsedNumericAt id | throwError "unexpected external {reprStr id}"
    unless moduleId == Sequences.naturalsId && arity == op.arity do
      throwError "unexpected external {reprStr id}"
    let found ← Meta.mkDecideProof (← Meta.mkEq
      (mkApp (mkConst ``Sequences.parsedNumericAt) (toExpr id)) (← Meta.mkAppM ``Option.some #[toExpr op]))
    return mkApp4 (mkConst ``numeric) (toExpr unit) (toExpr op) found (← terms args)
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  quoteTerm (← lower (← fixture) name)

private def expectLowering (checked : Checked) (name : String) (expected : BindingId) :
    TermElabM Unit := do
  let result := checked.lowerState 48 (← idOf checked.registry name)
  match result with
  | .error (.lowering ⟨_, .missingPrimitive rejected⟩) =>
    unless rejected == expected do throwError "{name} rejected {reprStr rejected}"
  | _ => throwError "{name} was not rejected at {reprStr expected}: {reprStr (result.map (·.term))}"

-- Pinned bodies, the STRING primitive, withheld operators and unchanged profiles.
run_cmd Elab.Command.liftTermElabM do
  let checked ← fixture
  -- `\o` and `SubSeq` expand their own pinned bodies; `STRING` is the external primitive.
  let .eq false (.function _ concatSite _ _ _ _) (.string _ "a\"\\b") ← lower checked "Joined"
    | throwError "unexpected \\o term"
  unless concatSite == bodySite concatUnit do throwError "\\o did not expand its pinned body"
  let .eq false (.function _ sliceSite _ _ _ _) (.string _ "\"b\\") ← lower checked "Middle"
    | throwError "unexpected SubSeq term"
  unless sliceSite == bodySite subSeqUnit do throwError "SubSeq did not expand its pinned body"
  let .mem false (.function _ inSite _ _ _ _) (.external stringIn 0 _ []) ← lower checked "JoinedIn"
    | throwError "unexpected STRING membership term"
  unless inSite == bodySite concatUnit && stringIn == Strings.stringId do
    throwError "STRING membership did not lower to the primitive"
  -- Withheld Sequences operators stay unsupported on string operands in this profile.
  let withheld ← resolveSource (← parse ("---- MODULE Withheld ----\nEXTENDS Naturals, Sequences\n" ++
    "H == Head(\"ab\")\nA == Append(\"ab\", \"c\")\nT == Tail(\"ab\")\nS == \"ab\" \\in Seq(STRING)\n" ++
    "====") )
  for (name, unit) in [("H", 5), ("A", 4), ("T", 6), ("S", 1)] do
    expectLowering withheld name (.declared ⟨Sequences.sequencesId, [.unit unit]⟩)
  -- The slices profile alone keeps `STRING` unsupported, and the strings profile
  -- alone has no Sequences module to resolve against.
  let source ← parse (include_str "Fixtures/StringSequencesSource.tla")
  let slices ← ofExcept ((Sequences.Slices.resolve (← standards) [(root, .parsed source imports)] root).mapError reprStr)
  let .error (.lowering ⟨_, .unsupportedBuiltin (.builtin (.ident "STRING"))⟩) :=
      slices.lowerState 48 (← idOf slices.registry "JoinedIn")
    | throwError "the slices profile lowered STRING"
  if let .ok _ := Strings.resolve [(root, .parsed source imports)] root then
    throwError "the strings profile resolved the pinned Sequences imports"
  -- A caller cannot redeclare the builtin.
  let shadow ← parse "---- MODULE Shadow ----\nEXTENDS Sequences\nSTRING == {}\nP == \"a\" \\in STRING\n===="
  let .error ⟨_, .conflictingName (.ident "STRING") (.builtin (.ident "STRING"))⟩ :=
      resolve (← standards) [(root, .parsed shadow imports)] root
    | throwError "a caller redeclared STRING"
  logInfo "Pinned bodies, STRING primitive, withheld operators and profile controls passed"

end

private def lenEscaped : Expr := by_elab emit "LenEscaped"
private def lenEmpty : Expr := by_elab emit "LenEmpty"
private def escapedRightUnit : Expr := by_elab emit "EscapedRightUnit"
private def emptyLeftUnit : Expr := by_elab emit "EmptyLeftUnit"
private def joined : Expr := by_elab emit "Joined"
private def joinedLen : Expr := by_elab emit "JoinedLen"
private def joinedIn : Expr := by_elab emit "JoinedIn"
private def middle : Expr := by_elab emit "Middle"
private def emptySlice : Expr := by_elab emit "EmptySlice"
private def sliceIn : Expr := by_elab emit "SliceIn"
private def adjacent : Expr := by_elab emit "Adjacent"
private def fieldKey : Expr := by_elab emit "FieldKey"
private def outsideJoined : Expr := by_elab emit "OutsideJoined"
private def wideLen : Expr := by_elab emit "WideLen"
private def astralLen : Expr := by_elab emit "AstralLen"
private def mixedJoined : Expr := by_elab emit "MixedJoined"
private def tupleJoined : Expr := by_elab emit "TupleJoined"
private def belowDomain : Expr := by_elab emit "BelowDomain"
private def aboveDomain : Expr := by_elab emit "AboveDomain"
private def nonSequence : Expr := by_elab emit "NonSequence"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private abbrev ascii : Repertoire := Repertoire.bookAscii

private noncomputable abbrev E (term : Expr) : Value.{u} :=
  eval policy collection ascii valuation term (fun _ => .set .empty)

private abbrev D := Denotes.{u} policy collection ascii valuation

private def escaped : String := "a\"b\\c\td\ne\x0cf\rg"

private theorem lit (s : String) : D policy collection valuation (.string rfl s) (Value.string s) :=
  denotes_string policy collection ascii valuation s

private theorem num (n : Nat) : D policy collection valuation (.numeral n) (.integer n) := fun _ => rfl

private theorem eval_eq {left right : Expr} {l r : Value.{u}}
    (hl : D policy collection valuation left l) (hr : D policy collection valuation right r)
    (w : Nat → Value.{u}) :
    eval policy collection ascii valuation (.eq false left right) w = Value.ofProp (l = r) := by
  change policy.booleans.ofProp (eval policy collection ascii valuation left w =
    eval policy collection ascii valuation right w) = _
  rw [hl, hr, Tagged.Policy.ofProp_eq]

private theorem eval_mem {element : Expr} {v : Value.{u}} (h : D policy collection valuation element v)
    (w : Nat → Value.{u}) :
    eval policy collection ascii valuation (.mem false element stringSet) w =
      Value.ofProp ((SetData.strings ascii).mem v) := by
  change policy.booleans.ofProp ((eval policy collection ascii valuation element w).mem
    (eval policy collection ascii valuation stringSet w)) = _
  rw [h, eval_stringSet, Value.mem_set, Tagged.Policy.ofProp_eq]

private theorem ofProp_true {p : Prop} (h : p) : Value.ofProp.{u} p = .boolean true := by
  simp [Value.ofProp, h]

private theorem ofProp_false {p : Prop} (h : ¬ p) : Value.ofProp.{u} p = .boolean false := by
  simp [Value.ofProp, h]

private theorem string_congr {s t : String} (h : s.toList = t.toList) :
    Value.string.{u} s = Value.string t := by
  unfold Value.string; rw [h]

private theorem ascii_mem {s : String} (h : ascii.firstOutside s = none) :
    (SetData.strings ascii).mem (Value.string.{u} s) :=
  SetData.string_mem_strings_iff_firstOutside.mpr h

private theorem len_lit (slot : Nat) (s : String) :
    D policy collection valuation (lenTerm slot (.string rfl s)) (.integer s.length) :=
  denotes_lenTerm_string policy collection ascii valuation slot (lit policy collection valuation s)

/-! ### Book-model equations that pinned TLC also checks -/

/-- `Len(Escaped) = 13` and `Len(Empty) = 0`. -/
private theorem parsed_lengths :
    E policy collection valuation lenEscaped = .boolean true ∧
    E policy collection valuation lenEmpty = .boolean true :=
  ⟨(eval_eq policy collection valuation (len_lit policy collection valuation _ escaped)
      (num policy collection valuation 13) _).trans (ofProp_true (congrArg _ (by decide))),
    (eval_eq policy collection valuation (len_lit policy collection valuation _ "")
      (num policy collection valuation 0) _).trans (ofProp_true rfl)⟩

private theorem concat_lit {key a b c d : Nat} (s t : String) :
    D policy collection valuation
      (concatTerm key a b c d (.string rfl s) (.string rfl t) (.string rfl s) (.string rfl s)
        (.string rfl t) (.string rfl s)) (Value.string (s ++ t)) :=
  denotes_concatTerm_string policy collection ascii valuation (lit policy collection valuation s)
    (lit policy collection valuation s) (lit policy collection valuation s)
    (lit policy collection valuation s) (lit policy collection valuation t)
    (lit policy collection valuation t)

/-- The escaped literal and `""` around `\o`: `Escaped \o Empty = Escaped`,
`"" \o "a\tb" = "a\tb"`, `"a\"" \o "\\b" = "a\"\\b"` and
`Len("ab" \o "c\n") = 4`. -/
private theorem parsed_concat :
    E policy collection valuation escapedRightUnit = .boolean true ∧
    E policy collection valuation emptyLeftUnit = .boolean true ∧
    E policy collection valuation joined = .boolean true ∧
    E policy collection valuation joinedLen = .boolean true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation (concat_lit policy collection valuation escaped "")
      (lit policy collection valuation _) _).trans (ofProp_true (by rw [String.append_empty]; rfl))
  · exact (eval_eq policy collection valuation (concat_lit policy collection valuation "" "a\tb")
      (lit policy collection valuation _) _).trans (ofProp_true (by rw [String.empty_append]))
  · exact (eval_eq policy collection valuation (concat_lit policy collection valuation "a\"" "\\b")
      (lit policy collection valuation _) _).trans
      (ofProp_true (string_congr (by rw [String.toList_append]; decide)))
  · exact (eval_eq policy collection valuation
      (denotes_lenTerm_string policy collection ascii valuation _
        (concat_lit policy collection valuation "ab" "c\n"))
      (num policy collection valuation 4) _).trans
      (ofProp_true (congrArg _ (by rw [String.length_append]; decide)))

private theorem slice_escaped {key m n : Nat} (lo : 1 ≤ m) (hi : n ≤ 13) (ordered : m ≤ n + 1) :
    D policy collection valuation
      (subSeqTerm key (.string rfl escaped) (.numeral m) (.numeral n) (.numeral m))
      (Value.string (String.ofList ((escaped.toList.drop (m - 1)).take (n + 1 - m)))) := by
  have h := denotes_subSeqTerm_string policy collection ascii valuation (key := key)
    (lit policy collection valuation escaped) (num policy collection valuation m)
    (num policy collection valuation n) (num policy collection valuation m)
    (by omega) (by rw [show escaped.length = 13 by decide]; omega) (by omega)
  simpa [show ((m : Int) - 1).toNat = m - 1 by omega, show ((n : Int) + 1 - m).toNat = n + 1 - m by omega]
    using h

/-- `SubSeq(Escaped, 2, 4) = "\"b\\"`, `SubSeq(Escaped, 4, 3) = Empty`, a valid
substring is in `STRING`, and `SubSeq(Escaped, 1, 6) \o SubSeq(Escaped, 7, 13) = Escaped`. -/
private theorem parsed_slices :
    E policy collection valuation middle = .boolean true ∧
    E policy collection valuation emptySlice = .boolean true ∧
    E policy collection valuation sliceIn = .boolean true ∧
    E policy collection valuation adjacent = .boolean true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (slice_escaped policy collection valuation (m := 2) (n := 4) (by omega) (by omega) (by omega))
      (lit policy collection valuation _) _).trans
      (ofProp_true (string_congr (by rw [String.toList_ofList]; decide)))
  · exact (eval_eq policy collection valuation
      (fun w => (eval_subSeqTerm policy collection ascii valuation (lit policy collection valuation escaped)
        (num policy collection valuation 4) (num policy collection valuation 3)
        (num policy collection valuation 4) w).trans (Value.subSeq_of_lt _ _ (by omega)))
      (lit policy collection valuation "") _).trans (ofProp_true Value.string_empty.symm)
  · exact (eval_mem policy collection valuation
      (slice_escaped policy collection valuation (m := 5) (n := 9) (by omega) (by omega) (by omega)) _).trans
      (ofProp_true (SetData.substring_mem_strings (ascii_mem (by decide)) _ _))
  · have first := fun {key} => slice_escaped policy collection valuation (key := key) (m := 1) (n := 6)
      (by omega) (by omega) (by omega)
    have rest := fun {key} => slice_escaped policy collection valuation (key := key) (m := 7) (n := 13)
      (by omega) (by omega) (by omega)
    have whole : (String.ofList ((escaped.toList.drop (1 - 1)).take (6 + 1 - 1)) ++
        String.ofList ((escaped.toList.drop (7 - 1)).take (13 + 1 - 7))).toList = escaped.toList := by
      rw [String.toList_append, String.toList_ofList, String.toList_ofList]
      decide
    exact (eval_eq policy collection valuation
      (denotes_concatTerm_string policy collection ascii valuation first first first first rest rest)
      (lit policy collection valuation escaped) _).trans (ofProp_true (string_congr whole))

/-- Concatenation closure: `"x\t" \o Escaped \in STRING`. -/
private theorem parsed_closure : E policy collection valuation joinedIn = .boolean true := by
  have tab : ascii.firstOutside "x\t" = none := by decide
  have esc : ascii.firstOutside escaped = none := by decide
  exact (eval_mem policy collection valuation (concat_lit policy collection valuation "x\t" escaped) _).trans
    (ofProp_true (SetData.append_mem_strings (ascii_mem tab) (ascii_mem esc)))

/-- `[ab |-> 1]["a" \o "b"] = [ab |-> 1].ab`: a computed key selects the field
exactly as the field name does, through the existing record encoding. -/
private theorem eval_index_eq {f₁ f₂ k₁ k₂ : Expr} {v : Value.{u}}
    (hf : ∀ w, eval policy collection ascii valuation f₁ w = eval policy collection ascii valuation f₂ w)
    (h₁ : D policy collection valuation k₁ v) (h₂ : D policy collection valuation k₂ v)
    (w : Nat → Value.{u}) :
    eval policy collection ascii valuation (.eq false (.index rfl f₁ k₁) (.index rfl f₂ k₂)) w =
      .boolean true := by
  change policy.booleans.ofProp
    (Value.apply policy.numeric (eval policy collection ascii valuation f₁ w)
      (eval policy collection ascii valuation k₁ w) =
     Value.apply policy.numeric (eval policy collection ascii valuation f₂ w)
      (eval policy collection ascii valuation k₂ w)) = _
  rw [hf, h₁, h₂, Tagged.Policy.ofProp_eq]
  exact ofProp_true rfl

private theorem parsed_field_key : E policy collection valuation fieldKey = .boolean true := by
  have ab : ("a" ++ "b").toList = "ab".toList := by rw [String.toList_append]; decide
  exact eval_index_eq policy collection valuation (fun _ => rfl)
    (fun w => (concat_lit policy collection valuation "a" "b" w).trans (string_congr ab))
    (lit policy collection valuation "ab") _

/-- `Len("é") = 1`: one Unicode scalar, one character. TLC agrees. -/
private theorem parsed_wide : E policy collection valuation wideLen = .boolean true :=
  (eval_eq policy collection valuation (len_lit policy collection valuation _ "é")
    (num policy collection valuation 1) _).trans (ofProp_true (congrArg _ (by decide)))

/-! ### Book-model-only values

Pinned TLC differs here. Its `STRING` holds every Java string, its `Len`
counts UTF-16 code units, and its string overrides reject mixed or
out-of-domain operands instead of evaluating the pinned bodies. -/

/-- `"Hi" \o "!" \in STRING` is FALSE: `!` is outside the book's repertoire
(TLC: TRUE). -/
private theorem parsed_outside : E policy collection valuation outsideJoined = .boolean false :=
  (eval_mem policy collection valuation (concat_lit policy collection valuation "Hi" "!") _).trans
    (ofProp_false fun h => Repertoire.bang_not_mem_bookAscii
      (SetData.string_mem_strings.mp h '!' (by rw [String.toList_append]; decide)))

/-- `Len("😀") = 1`: one Unicode scalar (TLC: 2, the UTF-16 length). -/
private theorem parsed_astral : E policy collection valuation astralLen = .boolean true :=
  (eval_eq policy collection valuation (len_lit policy collection valuation _ "😀")
    (num policy collection valuation 1) _).trans (ofProp_true (congrArg _ (by decide)))

private theorem ab_tuple : D policy collection valuation (.string rfl "ab")
    (.tuple ("ab".toList.map Value.character)) := lit policy collection valuation "ab"

/-- `"ab" \o <<1>> \in STRING` is FALSE: the result has an integer position
(TLC: an error). -/
private theorem parsed_mixed : E policy collection valuation mixedJoined = .boolean false := by
  have one : D policy collection valuation (.tuple rfl [.numeral 1]) (.tuple [.integer 1]) := fun _ => rfl
  have ab := ab_tuple policy collection valuation
  exact (eval_mem policy collection valuation
    (denotes_concatTerm_tuple policy collection ascii valuation ab ab ab ab one one) _).trans
    (ofProp_false (SetData.tuple_integer_not_mem_strings _ [] 1))

/-- `<< >> \o "ab" = "ab"`: strings are tuples (TLC: an error). -/
private theorem parsed_tuple_left : E policy collection valuation tupleJoined = .boolean true := by
  have empty : D policy collection valuation (.tuple rfl []) (.tuple []) := fun _ => rfl
  have ab := ab_tuple policy collection valuation
  exact (eval_eq policy collection valuation
    (denotes_concatTerm_tuple policy collection ascii valuation empty empty empty empty ab ab)
    ab _).trans (ofProp_true rfl)

/-- `SubSeq("abc", 0, 1)` and `SubSeq("abc", 3, 4)` keep the reference length
and read `"abc"[0]` and `"abc"[4]` through the fixed application policy (TLC:
an error). -/
private theorem parsed_out_of_domain (outer : Unspecified.{u}) :
    Value.apply outer (E policy collection valuation belowDomain) (.integer 1) =
      policy.numeric .apply [Value.string "abc", .integer 0] ∧
    Value.apply outer (E policy collection valuation belowDomain) (.integer 2) = Value.character 'a' ∧
    Value.apply outer (E policy collection valuation aboveDomain) (.integer 1) = Value.character 'c' ∧
    Value.apply outer (E policy collection valuation aboveDomain) (.integer 2) =
      policy.numeric .apply [Value.string "abc", .integer 4] := by
  have abc : D policy collection valuation (.string rfl "abc") (.tuple ("abc".toList.map Value.character)) :=
    lit policy collection valuation "abc"
  have below : E policy collection valuation belowDomain =
      Value.subSeq policy.numeric (.tuple ("abc".toList.map Value.character)) 0 1 :=
    eval_subSeqTerm policy collection ascii valuation abc (num policy collection valuation 0)
      (num policy collection valuation 1) (num policy collection valuation 0) _
  have above : E policy collection valuation aboveDomain =
      Value.subSeq policy.numeric (.tuple ("abc".toList.map Value.character)) 3 4 :=
    eval_subSeqTerm policy collection ascii valuation abc (num policy collection valuation 3)
      (num policy collection valuation 4) (num policy collection valuation 3) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, Value.apply_subSeq_outside _ _ _ (i := 1) (by omega) (by omega) (by simp)]; rfl
  · rw [below, Value.apply_subSeq _ _ _ (by omega) (by omega),
      Value.apply_tuple_of_mem _ _ (by omega) (by simp)]; rfl
  · rw [above, Value.apply_subSeq _ _ _ (by omega) (by omega),
      Value.apply_tuple_of_mem _ _ (by omega) (by simp)]; rfl
  · rw [above, Value.apply_subSeq_outside _ _ _ (i := 2) (by omega) (by omega) (by simp)]; rfl

/-- An expanded `s \o t` whose constructor bound is not a set reaches the
fixed collection policy with that bound. -/
private theorem eval_concatTerm_invalid {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    (h₁ : D policy collection valuation s₁ s) (k₁ : D policy collection valuation t₁ t)
    (invalid : (Value.interval policy.numeric (.integer 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t))).asSet =
        none) (w : Nat → Value.{u}) :
    eval policy collection ascii valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w =
      collection (.function (Value.interval policy.numeric (.integer 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)))) := by
  have bound : eval policy collection ascii valuation
      (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w =
      Value.interval policy.numeric (.integer 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply,
      eval_lenTerm policy collection ascii valuation a h₁, eval_lenTerm policy collection ascii valuation b k₁]
    rfl
  change (policy.collectionOperations collection).function
    (eval policy collection ascii valuation (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w)
    _ = _
  rw [bound]
  simp [Tagged.Policy.collectionOperations, invalid]

/-- `"ab" \o TRUE`: with policies whose results on `TRUE` are not sets or
integers, `Len(TRUE)` is the no-witness choice and the constructor bound
reaches the fixed collection policy (TLC: an error). -/
private theorem parsed_nonsequence
    (hd : (policy.numeric .domain [.boolean true]).asSet = none)
    (ha : (policy.numeric .add [.integer 2, policy.choice.noWitness]).asInt = none)
    (hn : policy.choice.noWitness.asInt = none)
    (hi : (policy.numeric .interval [.integer 1,
      policy.numeric .add [.integer 2, policy.choice.noWitness]]).asSet = none) :
    E policy collection valuation nonSequence = collection (.function
      (policy.numeric .interval [.integer 1, policy.numeric .add [.integer 2, policy.choice.noWitness]])) := by
  have lenTrue : Value.lenChoice policy.numeric policy.choice (.boolean true) = policy.choice.noWitness :=
    Value.lenChoice_of_no_length _ _ fun n h => by
      rw [Value.domain_nonfunction _ (Value.asFunction_boolean true), Value.interval_integer] at h
      simp [h] at hd
  have value : Value.interval policy.numeric (.integer 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice (Value.string.{u} "ab"))
      (Value.lenChoice policy.numeric policy.choice (.boolean true))) =
      policy.numeric .interval [.integer 1, policy.numeric .add [.integer 2, policy.choice.noWitness]] := by
    rw [Value.lenChoice_string, lenTrue, show ("ab".length : Int) = 2 by decide]
    simp [Value.add, Value.interval, hn, ha]
  rw [← value]
  exact eval_concatTerm_invalid policy collection valuation (lit policy collection valuation "ab")
    (fun _ => rfl) (value ▸ hi) _

open Lean in
run_cmd do
  let declarations := [``parsed_lengths, ``parsed_concat, ``parsed_slices, ``parsed_closure,
    ``parsed_field_key, ``parsed_wide, ``parsed_outside, ``parsed_astral, ``parsed_mixed,
    ``parsed_tuple_left, ``parsed_out_of_domain, ``parsed_nonsequence,
    ``eval_stringSet, ``denotes_string, ``eval_numeric, ``eval_lenTerm, ``eval_concatTerm,
    ``eval_subSeqTerm, ``denotes_lenTerm_string, ``denotes_concatTerm_tuple,
    ``denotes_concatTerm_string, ``denotes_subSeqTerm_string,
    ``Value.lenChoice_string, ``Value.concatBody_string, ``Value.subSeq_string,
    ``SetData.append_mem_strings, ``SetData.substring_mem_strings,
    ``SetData.tuple_integer_not_mem_strings]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "String sequence source equations, string laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.StringSequencesSource
