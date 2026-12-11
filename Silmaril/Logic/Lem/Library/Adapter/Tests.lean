module

import Silmaril.Logic.Lem.Library.Adapter.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Library rules in the common file linker and composed policies -/

namespace Silmaril.Logic.Lem.Library.Adapter.Tests
open Core Elaboration

-- Kernel reduction must not inspect the carrier equality or the scalar
-- inclusion when a later equation evaluates an earlier Bool symbol.
example {D base : TypeModel} {r : Rules} (basis : BasisIn base r) (hd : D = Scalar.types base)
    (o : Boolean.Op) (x y : Bool) :
    let w := World.start r D
    applyIn w o (symbolDefinition basis w rfl hd (.boolean o)).val x y = o.result x y := by
  cases o <;> cases x <;> cases y <;> rfl

private def run (t : Surface.Target) (sources : Sources) : Check (List Bool) :=
  (linkSourcesWith (rules t .unit) (Scalar.types .unit) (standard t .unit) sources).map
    fun b => b.development.claims.map Claim.run

private def strings := ("string.lem", "
val toString : list char -> string
val toCharList : string -> list char
val stringLength : string -> nat")

private def nums := ("num.lem", "
type int type integer
val natLess : nat -> nat -> bool
val integerMinus : integer -> integer -> integer")

private def client := ("use.lem", "
open import Num String
let nothing : unit = ()
let high : char = #'\\255'
let f s = stringLength (toString (toCharList s))
assert utf8 : natLess (f \"a\") (f \"é\")
assert negative : natLess (f \"a\") (f \"\")
let one : bit = #1")

#guard (run .hol [client, strings, nums]).toOption == some [true, false]
#guard (run .isabelle [client, nums, strings]).toOption == some [true, false]

private def rejects (name text why : String) : Bool :=
  match run .hol [(name ++ ".lem", text)] with
  | .ok _ => false
  | .error e => (Surface.parseFileNamed (name ++ ".lem") text).isOk && e.message.contains why

#guard rejects "test" "let x = #'\\256'" "outside byte"
#guard rejects "test" "let x : bool = #0" "type mismatch"
#guard rejects "test" "let x : nat = 1" "Numeral"
#guard rejects "other" "val stringLength : string -> nat" "no active definition"
#guard rejects "string" "val stringLength : string -> bool" "no matching external"
#guard rejects "num" "type integer val intNegate : integer -> integer" "no matching external"
#guard rejects "num" "val intNegate : int -> int" "unknown type"
#guard rejects "num" "type int type int" "publication"
#guard rejects "string" "val stringLength : string -> nat let stringLength s = false" "duplicate"
#guard rejects "bool" "val not : bool -> bool let not a = not a" "no preceding"
#guard rejects "bool" "val not : bool -> bool let not a = match a with false -> true end" "truth table"
#guard rejects "bool" "val not [`fake`] : bool -> bool let not a = if a then false else true" "specification"
#guard rejects "bool" "val not : bool -> bool let not a = a" "incorrect Bool"
#guard rejects "bool" "val not : bool -> bool declare hol target_rep function not = `~`" "no active"

private def failure := ("assert_extra.lem", "
val failwith : forall 'b. string -> 'b
let there : unit = failwith \"x\"
assert at_bool : failwith \"y\"")

#guard (run .hol [failure]).toOption == some [false]
#guard (run .isabelle [failure]).toOption == some [false]
#guard rejects "assert_extra" "val failwith : string -> bool" "no matching external"
#guard rejects "assert_extra" "open import {hol} `otherTheory`" "unsupported active backend"
#guard rejects "string" "open import {hol} `stringTheory` `lemTheory`" "unsupported active backend"
#guard rejects "num" "open import {hol} `integerTheory`" "unsupported active backend"
#guard rejects "test" "open import {hol} `ternaryComparisonsTheory`" "unsupported active backend"
#guard rejects "basic_classes" "open import {hol} `ternaryComparisonsTheory` assert x : LESS"
  "unbound value"

-- Clients may request only the exact manual imports. Never let the
-- client rule take over another adapter’s library or a nested scope.
#guard rejects "use" "open import {hol} `$LIB_DIR/Lem`" "unsupported active backend"
#guard rejects "use" "open import {hol} `set_relationTheory` `otherTheory`" "unsupported active backend"
#guard rejects "num" "open import {hol} `set_relationTheory`" "unsupported active backend"
#guard rejects "use" "open import {hol} `set_relationTheory` assert x : LESS" "unbound value"
#guard rejects "use" "open import {hol} `set_relationTheory` open import {hol} `set_relationTheory`" "duplicate"
#guard (theoryImports .isabelle ["Sorting"]).isNone
#guard (theoryImports .isabelle ["Use", "Inner"]).isNone

private def basicImport := ("basic_classes.lem", "open import {hol} `ternaryComparisonsTheory`")

#guard match linkSourcesWith (rules .hol .unit) (Scalar.types .unit) (standard .hol .unit) [basicImport] with
  | .ok b => match b.development.files.jobs with
    | [.install _ _ p] => p == importSite
    | _ => false
  | .error _ => false

#guard match linkSourcesWith (rules .isabelle .unit) (Scalar.types .unit) (standard .isabelle .unit) [basicImport] with
  | .ok b => b.development.files.jobs.isEmpty
  | .error _ => false

#guard rejects "bool" "declare {hol} rename module = foo declare {hol} rename module = bar" "duplicate"
#guard rejects "string" "val stringLength : string -> nat
  declare hol target_rep function stringLength x y = `LENGTH`" "invalid library representation"

-- Obtain the preceding scope from the actual installation job.
private def printerSite (t : Surface.Target) (k : Scalar.Number) : Option (Scope × Surface.Decl) := do
  let target := if t == .hol then "hol" else "isabelle"
  let ty := k.name
  let text := (if k == .nat then "" else "type " ++ ty ++ "\n") ++
    s!"val {ty}FromNumeral : numeral -> {ty}\ndeclare {target} target_rep function {ty}FromNumeral x = (``x : {ty})"
  let some b := (linkSourcesWith (rules t .unit) (Scalar.types .unit) (standard t .unit) [("num.lem", text)]).toOption | none
  b.development.files.jobs.findSome? fun
    | .install s d _ => if d.val matches .directive (.termRep ..) then some (s, d) else none
    | _ => none

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [Scalar.Number.nat, .natural, .int, .integer].all fun k =>
    (printerSite t k).any fun (s, d) => numeralPrinter t s d (.scalar (.fromNumeral k))

private def printerMisses : Bool := Id.run do
  let some (s, d) := printerSite .hol .nat | return false
  let e := Symbol.scalar (.fromNumeral .nat)
  if numeralPrinter .isabelle s d e || numeralPrinter .ocaml s d e ||
      numeralPrinter .hol s d (.scalar (.fromNumeral .natural)) ||
      numeralPrinter .hol {s with path := ["Other"]} d e ||
      numeralPrinter .hol {s with exports := .mk [] [] []} d e then return false
  let some f := (Surface.parseFileNamed "num.lem" "val natFromNumeral : nat -> nat").toOption | return false
  let [fake] := f.decls | return false
  let wrong := {s.exports.symbols with sources := [(e.key, fake.val)]}
  if numeralPrinter .hol {s with exports := .table [] [] [] wrong} d e then return false
  for rhs in ["x = (``x : bool)", "x = (``y : nat)", "x = (`other` x : nat)",
              "x = (x : nat)", "x y = (``x : nat)", "x = (``x x : nat)", "x = (``A.x : nat)"] do
    let text := "declare hol target_rep function natFromNumeral " ++ rhs
    let some f := (Surface.parseFileNamed "num.lem" text).toOption | return false
    let [d] := f.decls | return false
    if numeralPrinter .hol s d e then return false
  return true

#guard printerMisses

-- Misleading backend text is stored as an obligation and cannot change an equation.
private def dubious := ("bool.lem", "
val not : bool -> bool
let not x = if x then false else true
declare hol target_rep function not = `UNVERIFIED`
assert neg : not false")

#guard match linkSourcesWith (rules .hol .unit) (Scalar.types .unit) (standard .hol .unit) [dubious] with
  | .error _ => false
  | .ok b => b.development.claims.map Claim.run == [true] &&
    b.development.files.jobs.any fun j => match j with
      | .install _ ⟨_, .directive (.termRep ..)⟩ p => !p.metadata.isEmpty && p.values.isEmpty
      | _ => false

private def continuation : Check (List Bool) :=
  let t := Surface.Target.hol
  let other : Rules := {target := t, basis := Basis.on (@Lists.model (Scalar.types .unit))}
  let lists : Elaboration.Adapter other (Scalar.types .unit) := fun _ _ => {}
  let policy := other.union (rules t .unit) rfl
  let combined := lists.combine (adapter t .unit) rfl
  (linkSourcesWith policy (Scalar.types .unit) combined.hooks [nums, strings]).bind fun imports =>
    (parseSources [client]).bind fun fs =>
      -- Imports survive even when the continuation installs no declarations.
      (linkAfter {expression := combined.hooks.expression} imports.development fs).map fun b => b.claims.map Claim.run

#guard continuation.toOption == some [true, false]

private def unrelated := Scalar.head ["Example"] "t"
private abbrev prepared := (Scalar.types .unit).bind unrelated (fun _ _ => ⟨Nat, 0⟩)
private theorem kept : Scalar.Realizes prepared :=
  (Scalar.realizes_types .unit).congr fun c hc =>
    TypeModel.bind_other (Scalar.types .unit) (c := unrelated) (d := c)
      (fun he => (show unrelated ∉ Scalar.heads by decide) (he.symm ▸ hc)) _

private def checkPrepared (t : Surface.Target) (ss : Sources) : Check (List Bool) :=
  (linkSourcesWith (rules t prepared) prepared (adapterAt t kept).hooks ss).map
    fun b => b.development.claims.map Claim.run

#guard (checkPrepared .hol [strings, nums, client]).toOption == some [true, false]
#guard (checkPrepared .isabelle [strings, nums, client]).toOption == some [true, false]

-- The collection component has no declaration rule and only handles
-- nonliteral nodes. Prove governance before using the actual import jobs.
open scoped Shallow

private abbrev table := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning
private theorem sets : Sugar.Sets.Realizes (Scalar.types table) := Sugar.Sets.realizes_bind .unit
private def collection (t : Surface.Target) := Sugar.Adapter.standardRules t sets
private def shared (t : Surface.Target) :=
  (rules t table).union (collection t) rfl

private def composed (t : Surface.Target) : Hooks (some (shared t)) (Scalar.types table) :=
  ((adapter t table).combine (Sugar.Adapter.standard t sets) rfl).hooks

private theorem libraryJobs {t s d p} : Governed (shared t) table s d p :=
  Governed.union (b := collection t) Governed.self (fun _ _ h => h.elim False.elim fun ⟨_, bad⟩ => bad.elim) rfl

example {t l} : GovernedLiteral (shared t) table (.lit l) := by
  refine GovernedLiteral.union (b := collection t) GovernedLiteral.self ?_ rfl
  rintro _ _ _ _ _ _ _ (bad | ⟨_, bad, _⟩) <;> cases bad

-- The declaration is verbatim from rems-project/lem, library/string.lem
-- at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
private def library := lem_files% ["string.lem" => "val stringLength : string -> nat"]
private def consumer := lem_files% ["use.lem" => "include import String"]
private def loaded := lem_link% library with (shared .hol) (Scalar.types table) (composed .hol)
private def continued := lem_after% loaded consumer (composed .hol)
private abbrev lengthOp := Symbol.scalar .stringLength
private def reexported := lem_export% continued.development ["Use", "stringLength"] lengthOp.scheme

private def libFile := library.val.head (by intro h; cases h)
private def spec := libFile.decls.head (by intro h; cases h)
private def site := fileScope [] (.start (shared .hol) (Scalar.types table)) libFile "String"

private theorem firstJob :
    Job.install site spec lengthOp.publication ∈ continued.development.files.jobs :=
  List.mem_cons_self ..

example : reexported.apply Fin.elim0 = List.length (α := UInt8) :=
  Symbol.shallow_eq reexported (by lem_rfl)
    (installedSymbol (e := lengthOp) continued.development libraryJobs firstJob rfl).2 _

-- Kernel replay of a function body calling the external in a second file.
private def isaHooks := standard .isabelle .unit
private def imported := lem_link% library with (rules .isabelle .unit) (Scalar.types .unit) isaHooks
private def call := lem_files% ["use.lem" => "import String let len s = String.stringLength s"]
private def used := lem_after% imported call isaHooks
private def lenRef := lem_export% used.development ["Use", "len"] lengthOp.scheme
private def len : List UInt8 → Nat := lem_at% lenRef []

example (s : List UInt8) : len s = s.length := by lem_rfl
example : len "é".toUTF8.data.toList = 2 := by lem_rfl

end Silmaril.Logic.Lem.Library.Adapter.Tests
