module

import Silmaril.Logic.Lem.Library.Adapter.Thms
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Library rules in the common file linker and composed policies -/

namespace Silmaril.Logic.Lem.Library.Adapter.Tests
open Core Elaboration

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
#guard rejects "bool" "declare {hol} rename module = foo declare {hol} rename module = bar" "duplicate"
#guard rejects "string" "val stringLength : string -> nat
  declare hol target_rep function stringLength x y = `LENGTH`" "invalid library representation"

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

end Silmaril.Logic.Lem.Library.Adapter.Tests
