module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
import Silmaril.Logic.Lem.CrossTarget.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.CrossTarget.Examples.Defs

/-! # Joint checking of the original source and discriminating differential cases -/

namespace Silmaril.Logic.Lem.CrossTarget.Tests
open Elaboration (Sources Key)

private def sample (s : String) : Sources := [("sample.lem", s)]

private def fresh := "let {hol} flag = true let {isabelle} flag = false assert probe : flag"
private def privateUse := "let {hol} flag = true assert {hol} p : flag"
private def early := "val flag : bool let {hol} flag = true assert p : flag let {isabelle} flag = false"
private def shadow := "module A = struct let flag = true end open A let {hol} flag = false assert p : flag"
private def conflict := "let {hol} flag = true let {isabelle} flag x = x"

-- A rejected pair of inferred signatures can still share all type carriers.
open scoped Shallow
private def splitBatch := lem_files% ["split.lem" => "let {hol} f = true let {isabelle} f x = x"]
private def splitH := lem_standard% splitBatch .hol
private def splitI := lem_standard% splitBatch .isabelle

example : (compare splitH splitI false).isOk = false := by decide +kernel

example : (world splitH).types = (world splitI).types :=
  linked_types_eq (splitBatch.standard_ok _) (splitBatch.standard_ok _) (by lem_rfl)

example : (inspectCoverage splitH splitI).isOk = false := by lem_rfl

private def gaps := lem_files% ["branch.lem" => "val flag : bool
let {hol;isabelle} flag = true
let {ocaml} flag = false
assert ok : flag"]
private def gapsH := lem_standard% gaps .hol
private def gapsI := lem_standard% gaps .isabelle
private def inspected := (Shallow.success (inspectCoverage gapsH gapsI true) (by lem_rfl)).val
private theorem gap : inspected.val.map (fun p => p.2.span.start.line) = [3] := by lem_rfl

example : ¬(compare gapsH gapsI true).isOk := by
  intro ok
  have e := inspected.property.1.trans ((inspection_strict _ _ _).mp ok).2
  have line := gap
  rw [e] at line
  cases line

private def overlap := "val flag : bool let {hol;ocaml} flag = true let {isabelle;ocaml} flag = false"
private def locked := "val flag : bool
  let inline {hol;ocaml} flag = true let inline {isabelle;ocaml} flag = false"
private def unseen := "let inline {ocaml} flag = z"
private def omitted := "let {ocaml} y = z"
open scoped Shallow in
private def numBatch := lem_files% ["num.lem" => "val natPow : nat -> nat -> nat
  let {ocaml} natPow x n = x
  declare hol target_rep function natPow = infix `**`
  declare isabelle target_rep function natPow = infix `^`"]
private def powerText := (fun {text} (_ : Shallow.Parsed [("num.lem", text)]) => text) numBatch
private def power (rhs : String) : Sources :=
  [("num.lem", powerText.replace "n = x" ("n = " ++ rhs) ++ "\nlet later x = x")]

private def sharedTuple := "val x : bool * bool * bool let {hol;isabelle} x = (true, true, false)"
private def tuple := "let {hol} x = (true, true, false) let {isabelle} x = (true, (true, false))"
open scoped Shallow in
private def tripleBatch := lem_files% ["sample.lem" => "val flags : list (bool * bool * bool)
  let {hol} flags = [(true, true, true)]
  let {isabelle} flags = [(true, false, true)]"]
private def triples := (fun {text} (_ : Shallow.Parsed [("sample.lem", text)]) => text) tripleBatch
private def mixed := triples.replace "(true, false, true)" "(true, (false, true))"
private def nestedPairs :=
  (mixed.replace "(true, true, true)" "(true, (true, true))").replace "bool * bool * bool" "bool * (bool * bool)"
private def aliasChoice (target : String) :=
  "val (++) [`append`] : bool -> bool -> bool
   let inline {hol;ocaml} append x y = x
   let {" ++ target ++ "} (++) x y = y
   assert a : true ++ false"
private def viaAlias := "val (++) [`append`] : bool -> bool -> bool let append x y = x assert a : true ++ false"
private def override (body : String) :=
  "let flag = true let inline {isabelle} flag = " ++ body ++ " assert p : flag"
private def reverse := "let inline {isabelle} flag = true let flag = true"
private def unused := "val flag : bool let {hol} flag = true"
private def spellings := "val flag : bool
  declare ascii_rep function flag = `another`
  declare {hol} ascii_rep function flag = `printed`
  let {hol} flag = true let {isabelle} flag = false assert p : another"

-- Different class paths, identical dictionary types.
private def twinClasses := "class (A 'a) val first : 'a -> bool end
class (B 'a) val second : 'a -> bool end
let {hol} foo x = first x
let {isabelle} foo x = second x"

-- Pinned Lem lets the first branch fix the prefix even without a val.
private def inherited := twinClasses.replace "= second x" "= true"

-- A common prefix can include a requirement unused by one branch.
-- A multi-field dictionary has a nested representation even at a
-- source signature with no tuple at all.
private def positive : Sources := [("positive.lem", "
  class (A 'a) val first : 'a -> bool val more : 'a -> bool end
  class (B 'a) val second : 'a -> bool end
  instance (A bool) let first x = true let more x = false end
  instance (B bool) let second x = false end
  val foo [`pick`] : forall 'a. B 'a, A 'a => 'a -> bool
  let {hol} foo x = first x
  let {isabelle} foo x = second x
  assert probe : pick true")]

private def modules : Sources := [
  ("client.lem", "include import Branch module Pick = A assert p : Pick.flag"),
  ("branch.lem", "module A = struct
    val flag : bool let {hol} flag = true let {isabelle} flag = false
    end module B = struct let flag = true end")]

private def unimplemented := "module M = struct
  val f [`alt`] : bool
  declare ascii_rep function f = `other`
  let {isabelle} f = true
  declare hol target_rep function alt = ;;
end
module N = M
declare ascii_rep function N.f = `alias`
assert {isabelle} p : alias"

private def valAlias := "val flag [`alias`] : bool "
private def reserved := " declare ocaml target_rep function alias = ;; "
private def beforeLet (ts : String) :=
  valAlias ++ reserved ++ " let {" ++ ts ++ "} flag = true let {isabelle} flag = false assert p : flag"
private def afterInline (ts : String) :=
  valAlias ++ " let flag = true let inline " ++ ts ++ "flag = true" ++ reserved
private def rewrites := [
  valAlias ++ " let flag = true" ++ reserved ++ "let inline {ocaml} flag = false",
  valAlias ++ " let flag = true" ++ reserved ++ "declare ocaml target_rep function flag = true",
  afterInline "{ocaml} "]

-- The result profile contains no product. The reference still needs
-- source tuple grouping to choose the right method inside each body.
private def dispatch (lists triple : Bool) : Sources :=
  let heads := "class (Tag 'a) val tag : 'a -> bool end
    instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end"
  let third := " instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end"
  let viaList := " instance forall 'a. Tag 'a => (Tag (list 'a))
    let tag xs = match xs with [] -> false | x :: _ -> tag x end end"
  let arg x := if lists then "[" ++ x ++ "]" else x
  let file := if lists then "prereq.lem" else "dispatch.lem"
  [(file, heads ++ (if triple then third else "") ++ (if lists then viaList else "") ++
    " val flag : bool let {hol} flag = tag " ++ arg "(true, true, true)" ++
    " let {isabelle} flag = tag " ++ arg "(true, (true, true))" ++ " assert probe : flag")]

-- The hidden instance can come immediately before or after the client.
-- With the two suppliers reversed Left is the final choice as well.
private def orders : List (Sources × Bool × Bool) :=
  match Examples.hiddenSources with
  | [b, l, c, r] =>
    let both := (c.1, c.2.replace "import Left" "import Left Right")
    [([b, l, c, r], true, false), ([b, l, r, c], false, false),
     ([b, r, l, c], true, true), ([b, l, r, both], false, false)]
  | _ => []

/-- Run each batch through one simultaneous upstream `-hol -isa` invocation.
An empty diagnostic means that the reference must accept the input. -/
public def cases : List (Sources × String) := [
  (Examples.sources, ""), (modules, ""), (sample fresh, ""), (sample privateUse, ""), (sample unused, ""),
  (sample (aliasChoice "isabelle"), ""), (sample viaAlias, ""), (sample spellings, ""),
  (sample (override "true"), ""), (sample (override "false"), ""),
  (Examples.shared, ""), (Examples.keptSources, ""), (Examples.agreeSources, ""),
  (dispatch false true, ""), (dispatch true true, ""),
  (dispatch false false, "unsatisfied type class constraint"),
  (dispatch true false, "unsatisfied type class constraint"),
  (sample (beforeLet "hol"), ""), (sample (afterInline ""), ""),
  (sample (beforeLet "hol;ocaml"), "already defined for targets: ocaml"),
  (sample unimplemented, ""),
  (sample (unimplemented.replace "assert {isabelle}" "assert"), "explicitly declared undefined for target hol"),
  (sample twinClasses, "unsatisfied type class constraint"), (sample inherited, ""), (positive, ""),
  (sample reverse, "already defined for targets: isabelle"),
  (sample early, "unbound variable for targets {isabelle}"),
  (sample shadow, "unbound variable for targets {isabelle}"),
  (sample omitted, "unbound variable: z"),
  (power "x", ""), (power "true", "type mismatch: applying val specification"),
  (power "later x", "unbound variable: later"), (power "natPow x n", ""),
  (sample locked, "ocaml target representation"),
  (sample unseen, "unbound variable: z"),
  (sample overlap, "already defined for targets: ocaml"),
  (sample (aliasChoice "isabelle;ocaml"), "already defined for targets: ocaml"),
  (sample conflict, "type mismatch: applying val specification"),
  (sample triples, ""), (sample nestedPairs, ""), (sample mixed, "type mismatch: applying val specification"),
  (sample sharedTuple, ""), (sample tuple, "type mismatch: applying val specification")] ++
  (orders.map fun (ss, _, _) => (ss, "")) ++
  rewrites.map fun input => (sample input, "ocaml target representation")

private def values (ss : Sources) : Option (List Bool × List Bool) :=
  (linkSources ss).toOption.map fun d =>
    ((observations d.hol).map Prod.snd, (observations d.isa).map Prod.snd)

private def rejects (src reason : String) (manual := false) : Bool :=
  match linkSources (sample src) manual with
  | .error d => d.span.start.file == "sample.lem" && d.message.contains reason
  | .ok _ => false

#guard values Examples.agreeSources == some ([true, true], [true, false])

-- All of these would pass a pair of separate checks.
#guard (rewrites ++ [beforeLet "hol;ocaml", conflict, overlap, locked, unseen, omitted, tuple,
    aliasChoice "isabelle;ocaml"]).all fun text =>
  (Standard.linkSources .hol (sample text)).isOk && (Standard.linkSources .isabelle (sample text)).isOk
#guard rejects conflict "incompatible"
#guard rejects overlap "ocaml"
#guard rejects locked "ocaml"
#guard rejects unseen "neither target installs"
#guard rejects (aliasChoice "isabelle;ocaml") "ocaml"
#guard rejects omitted "selected by neither"
#guard rejects tuple "tuple arity"
#guard (linkSources (sample sharedTuple) true).isOk
#guard (beforeLet "hol;ocaml" :: rewrites).all fun input => rejects input "ocaml"
#guard values (sample (beforeLet "hol")) == some ([true], [false])
#guard (linkSources (sample (afterInline ""))).isOk

#guard values Examples.shared == some ([true], [true])
#guard [false, true].all fun lists =>
  values (dispatch lists true) == some ([true], [false]) &&
    match linkSources (dispatch lists false) true with
    | .error e => e.message.contains "HOL4" && e.message.contains "dictionary"
    | .ok _ => false

#guard values (sample fresh) == some ([true], [false])
#guard rejects fresh "preceding val" true
#guard values (sample privateUse) == some ([true], [])
#guard rejects early "Isabelle/HOL"
#guard rejects shadow "Isabelle/HOL"
#guard values (sample (override "true")) == some ([true], [true])
#guard rejects (override "false") "equation"
#guard rejects reverse "duplicate"
#guard values (sample (aliasChoice "isabelle")) == some ([true], [false])
#guard values (sample viaAlias) == some ([true], [true])
#guard values modules == some ([true], [false])

private def lookup (ss : Sources) (name : Key) : Option Key :=
  match linkSources ss with
  | .error _ => none
  | .ok d => (d.require name).toOption.map Shared.key

#guard lookup modules ["Client", "Pick", "flag"] == some ["Branch", "A", "flag"]
#guard lookup modules ["Client", "B", "flag"] == some ["Branch", "B", "flag"]
#guard lookup (sample spellings) ["Sample", "another"] == some ["Sample", "flag"]
#guard (lookup (sample spellings) ["Sample", "printed"]).isNone
#guard (lookup (sample privateUse) ["Sample", "flag"]).isNone

-- Identical types and the same requested spelling cannot hide different owners.
private def swapped : Bool :=
  match linkSources modules with
  | .error _ => false
  | .ok d =>
    let ns (m : String) := Elaboration.Namespace.mk [] [("flag", ["Branch", m, "flag"])] []
    !sameScope (ns "A") (ns "B") &&
      !(require (world d.hol) (world d.isa) (ns "A") (ns "B") ["flag"]).isOk

#guard swapped

private def family := sample "val pick : forall ''n. ''n >= 1 => vector bool ''n -> bool
  let {hol} pick v = v.[0] let ~{hol} pick v = false assert ok : pick [|true|]"

#guard values family == some ([true], [false])
#guard match linkSources family true with
  | .error _ => false
  | .ok d => match d.require ["Sample", "pick"] with
    | .ok r => match r.sig with
      | .family s => s.lengths == 1 && s.scheme.ranges.length == 1
      | _ => false
    | .error _ => false

-- Equal lowered profiles alone used to admit this source.
private def sameDictionary : Bool := Id.run do
  let ss := sample twinClasses
  let k := ["Sample", "foo"]
  let .ok h := Standard.linkSources .hol ss | return false
  let .ok i := Standard.linkSources .isabelle ss | return false
  let some a := (qualifications h).lookup k | return false
  let some b := (qualifications i).lookup k | return false
  let .error e := compare h i | return false
  return decide (a.lower = b.lower ∧ a ≠ b) && e.span.start.line == 4

#guard sameDictionary
#guard rejects twinClasses "class constraints"
#guard rejects inherited "class constraints"
#guard values positive == some ([true], [false])
#guard match linkSources positive true with
  | .ok d => match d.require ["Positive", "pick"] with
    | .ok r => match (qualifications d.hol).lookup r.key with
      | some (.value q) => r.key == ["Positive", "foo"] &&
          q.needs.map (·.cls.path) == [["Positive", "B"], ["Positive", "A"]] &&
          r.sig.ambiguous && !(Profile.value q.plain).ambiguous
      | _ => false
    | _ => false
  | _ => false

private def checkOrder (ss : Sources) (early late : Bool) : Bool := Id.run do
  let .ok d := linkSources ss true | return false
  let k := ["Client", "answer"]
  let .ok h := replay d.hol k | return false
  let .ok i := replay d.isa k | return false
  let checked := match d.checkFinal k with
    | .ok _ => early == late
    | .error e => early != late && e.span.start.file == "client.lem" &&
        e.message.contains "HOL4" && e.message.contains "final instance table"
  let names := ss.map Prod.fst
  return d.hol.development.order.map (·.filename) == names &&
    d.isa.development.order.map (·.filename) == names &&
    checked && observations d.hol == [(["Client", "test"], early)] &&
    observations d.isa == observations d.hol && h.boolean? == some late && i.boolean? == some late &&
    h.check.isOk == (early == late) && i.check.isOk == (early == late)

#guard orders.length == 4 && orders.all fun (ss, a, b) => checkOrder ss a b

-- Lexical lookup of a secondary name, different bodies and different
-- results. Both definitions still agree with their own final translations.
#guard match linkSources positive true with
  | .ok d => (d.checkFinal ["Positive", "pick"]).isOk && !(d.checkFinal ["Positive", "absent"]).isOk
  | .error _ => false

-- Equal concrete answers are insufficient when the factory symbols differ.
#guard match linkSources (Examples.hiddenSources.map fun (f, text) => (f, text.replace "= false end" "= true end")) true with
  | .ok d => (replay d.hol ["Client", "answer"]).toOption.bind Replay.boolean? == some true &&
      !(d.checkFinal ["Client", "answer"]).isOk
  | .error _ => false

-- An ordinary definition without a class installation is outside the replay.
#guard match linkSources Examples.sources true with
  | .ok d => !(d.checkFinal ["Branch", "flag"]).isOk
  | .error _ => false

private def qualifiedFamily := sample "
  class (Test 'a) val test : 'a -> bool end
  instance (Test bool) let test b = b end
  val pick : forall 'a ''n. Test 'a; ''n >= 1 => vector 'a ''n -> bool
  let {hol} pick v = test v.[0]
  let {isabelle} pick v = false
  assert probe : pick [|true|]"

#guard values qualifiedFamily == some ([true], [false])
#guard match linkSources qualifiedFamily true with
  | .ok d => match (qualifications d.isa).lookup ["Sample", "pick"] with
    | some (.family q) => q.needs.map (·.cls.path) == [["Sample", "Test"]] && q.plain.scheme.ranges.length == 1
    | _ => false
  | _ => false

-- Two pattern equations in one recursive group introduce one function.
#guard values (sample "val all : list bool -> bool
  let rec all [] = true and all (x :: xs) = if x then all xs else false
  assert p : all [true]") == some ([true], [true])

-- The actual joint policy retains the unavailable alias on HOL4.
#guard match linkSources (sample unimplemented) true with
  | .error _ => false
  | .ok d => observations d.hol == [] && observations d.isa == [(["Sample", "p"], true)] &&
      !(d.require ["Sample", "alias"]).isOk && (world d.hol).vacant ["Sample", "M", "f"]
#guard rejects (unimplemented.replace "assert {isabelle}" "assert") "HOL4"

-- Also challenge the type-only policy directly with unrelated inputs.
private def absent (ss : Sources) :=
  Elaboration.linkSourcesWith (Elaboration.Unavailable.rules .hol) Core.TypeModel.unit
    (Elaboration.Unavailable.adapter .hol _).hooks ss

private def missingMatches : Bool := Id.run do
  let ss := sample unimplemented
  let .ok h := absent ss | return false
  let .ok i := Standard.linkSources .isabelle ss | return false
  let a := h.development
  let b := i.development
  let key := ["Sample", "M", "f"]
  let name := ["Sample", "alias"]
  let sig : Profile := .value ⟨0, .bool⟩
  let names := Elaboration.publicNames a.exports
  return (checkAvailability a b).isOk && (checkAvailability b a).isOk &&
    (checkAvailability a a).isOk && sameScope names (exports i) &&
    decide (declared a key = some sig) && decide (profile b.world key = some sig) &&
    a.world.vacant key && !(require a.world b.world names (exports i) name).isOk &&
    primary (a.files.jobs.flatMap jobAliases) name == key &&
    observations i == [(["Sample", "p"], true)]

#guard missingMatches
#guard !(absent (sample (unimplemented.replace "assert {isabelle}" "assert"))).isOk

-- Challenge the comparison directly with an independently checked
-- but differently typed implementation of the same qualified key.
private def mismatch (src reason : String) : Bool := Id.run do
  let .ok h := absent (sample unimplemented) | return false
  let .ok i := Standard.linkSources .isabelle (sample src) | return false
  let .error err := checkAvailability h.development i.development | return false
  return err.message.contains reason && err.span.start.file == "sample.lem" && err.span.start.line == 2

#guard mismatch "module M = struct let f b = b end" "incompatible"
#guard mismatch "module M = struct let g = false end" "missing signature on isabelle"

-- Erased ambiguity is recursive in the profile, including inside a list.
#guard rejects "let {hol} x = [(true, true, true)]
  let {isabelle} x = [(true, (true, true))]" "tuple arity"

private def shape (text : String) : Option Elaboration.Shape.Binding :=
  match linkSources (sample text) true with
  | .error _ => none
  | .ok d => (groupedPair? d.hol d.isa ["Sample", "flags"]).map Subtype.val

-- Distinguish source types even when the installed Core schemes are identical.
#guard match shape triples, shape nestedPairs with
  | some x, some y =>
    decide (x.scheme = y.scheme) && decide (x ≠ y) &&
    decide (x.key.val = .list (TupleShape.tuple [.bool, .bool, .bool])) &&
    decide (y.key.val = .list (.prod .bool (.prod .bool .bool)))
  | _, _ => false
#guard rejects mixed "Isabelle/HOL: tuple arity mismatch" true

-- Neither prover selects the OCaml body. Without the extra recheck
-- both wrong types and forward references would go unnoticed.
#guard [("true", "type mismatch"), ("later x", "unbound value \"later\""),
    ("natPow x n", "unbound value \"natPow\"")].all fun (rhs, diagnostic) =>
  let batch := power rhs
  (Standard.linkSources .hol batch).isOk && (Standard.linkSources .isabelle batch).isOk &&
    match linkSources batch true with
    | .ok _ => false
    | .error e => e.message.contains diagnostic && e.span.start.line == 2

-- Even an unrelated declaration separates the body from the val.
-- The diagnostic points at the inactive occurrence.
#guard
  let batch := [("num.lem", powerText.replace "let {ocaml}" "let separate = true\n  let {ocaml}")]
  (Standard.linkSources .hol batch).isOk && (Standard.linkSources .isabelle batch).isOk &&
    match linkSources batch true with
    | .ok _ => false
    | .error e => e.message.contains "immediately preceding live val" && e.span.start.line == 3

-- The two selected powers remain unchanged even when the well-typed
-- excluded alternative deliberately computes something different.
namespace Other
open scoped Shallow
set_option maxRecDepth 32768

private def ss := [("num.lem", powerText)]
private def h : Standard.Linked .hol ss := lem_standard% numBatch .hol
private def i : Standard.Linked .isabelle ss := lem_standard% numBatch .isabelle
private def d : Linked ss true :=
  ⟨h, i, (Shallow.success (compare h i true) (by lem_rfl)).val.down⟩

private abbrev powSig : Core.Scheme := ⟨0, .arr .nat (.arr .nat .nat)⟩

private def answers {t ss k l rhs} {b : Standard.Linked t ss} (a : OtherBody b k l rhs) :
    Option (Nat × Nat) := do
  let installed ← Shallow.value? b.development k powSig
  if eq : a.sig.scheme = powSig then
    let term : Elaboration.Body a.site.before.frag powSig := eq ▸ a.checked.term
    let eval : Nat → Nat → Nat := @Core.Term.value _ a.site.before.types _ _ a.site.before.runtime term Fin.elim0
    let run : Nat → Nat → Nat := installed.apply Fin.elim0
    return (eval 2 3, run 2 3)
  else none

private def pairs : List ((Nat × Nat) × (Nat × Nat)) := d.inactive.filterMap fun (path, decl) => do
  let .value (.plain _ b) := decl.val | none
  let (x, rhs) ← Elaboration.bindingRhs b
  let some p := otherPair? d.hol d.isa (path ++ [x.val]) decl.span rhs | none
  guard ((p.val.1.power? (.inl rfl)).isSome && (p.val.2.power? (.inr rfl)).isSome)
  return (← answers p.val.1, ← answers p.val.2)

example : linkSources ss true = .ok d ∧ pairs = [((2, 8), (2, 8))] :=
  ⟨(linkSources_iff d).mpr ⟨numBatch.standard_ok _, numBatch.standard_ok _⟩, by lem_rfl⟩

end Other

namespace Triples
open scoped Shallow
set_option maxRecDepth 8192

private def h : Standard.Linked .hol (sample triples) := lem_standard% tripleBatch .hol
private def i : Standard.Linked .isabelle (sample triples) := lem_standard% tripleBatch .isabelle
private def d : Linked (sample triples) true :=
  ⟨h, i, (Shallow.success (compare h i true) (by decide +kernel)).val.down⟩
private def pair := (groupedPair? d.hol d.isa ["Sample", "flags"]).get (by decide +kernel)

example : linkSources (sample triples) true = .ok d ∧
    pair.val.key.val = .list (TupleShape.tuple [.bool, .bool, .bool]) :=
  ⟨(linkSources_iff d).mpr ⟨tripleBatch.standard_ok _, tripleBatch.standard_ok _⟩, by decide +kernel⟩

end Triples

-- Check a quantified client without executing any universal predicate.
namespace Logical
open scoped Shallow

private def logical := lem_files% [
  "basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
    declare hol target_rep function unsafe_structural_equality = infix `=`
    declare isabelle target_rep function unsafe_structural_equality = infix `=`",
  "check.lem" => "include import Basic_classes
    val same : (bool -> bool) -> bool
    let {hol} same f = unsafe_structural_equality f f
    let {isabelle} same f = true
    assert refl : forall f. same f"]

private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) logical

private def batchH (q : (D : Core.TypeModel) → Standard.Predicates D) :=
  Shallow.success (Standard.linkFiles .hol logical.val (some q)) (by lem_rfl)
private def batchI (q : (D : Core.TypeModel) → Standard.Predicates D) :=
  Shallow.success (Standard.linkFiles .isabelle logical.val (some q)) (by lem_rfl)
private def h (q : (D : Core.TypeModel) → Standard.Predicates D) :=
  Standard.Linked.mk (batchH q).val.1 ⟨logical.val, logical.property, (batchH q).val.2⟩
private def i (q : (D : Core.TypeModel) → Standard.Predicates D) :=
  Standard.Linked.mk (batchI q).val.1 ⟨logical.val, logical.property, (batchI q).val.2⟩
private def pair (q : (D : Core.TypeModel) → Standard.Predicates D) : Linked sources true :=
  ⟨h q, i q, (Shallow.success (compare (h q) (i q) true) (by lem_rfl)).val.down⟩

example (q : (D : Core.TypeModel) → Standard.Predicates D) :
    linkSources sources true (some q) = .ok (pair q) :=
  (linkSources_iff (pair q) (some q)).mpr
    ⟨Standard.linkSources_of_files logical.property (batchH q).property,
     Standard.linkSources_of_files logical.property (batchI q).property⟩

end Logical
end Silmaril.Logic.Lem.CrossTarget.Tests
