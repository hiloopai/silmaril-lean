module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Target-specific class dictionaries

The class and instance are from tests/backends/classes3.lem at
reMs Lem 3802cb04 (NOTICES/Lem/LICENSE). This executable fixture
makes unavailable specifications explicit and supplies only the
numeric primitives needed to observe the retained methods.
-/

namespace Silmaril.Logic.Lem.Classes.Adapter.TargetTests
open Elaboration

private def num := "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
val natLess : nat -> nat -> bool
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
"

private def classes := "
open import Num
class ( TargetSpecific 'a )
  val method_all : 'a -> nat
  val {hol}      method_hol : 'a -> nat
  val {isabelle} method_isa : 'a -> nat
  val {coq}      method_coq : 'a -> nat
end

val inst_hol : bool -> nat
let {hol} inst_hol _ = 2
declare isabelle target_rep function inst_hol =

val inst_coq : bool -> nat
declare hol target_rep function inst_coq =
declare isabelle target_rep function inst_coq =

instance (TargetSpecific bool)
  let method_all _n = 0
  let method_hol = inst_hol
  let method_coq = inst_coq
  let method_isa _x = 1
end
"

private def client := "
open import Num Classes3
val call : forall 'a. TargetSpecific 'a => 'a -> nat
let {hol} call x = method_hol x
let {isabelle} call x = method_isa x
assert common : natLess (method_all true) 1
assert own : natLess (call true) 2
assert upper : natLess (call true) 3
assert positive : natLess 0 (call true)
"

private def observe (t : Surface.Target) (body use : String) :=
  (Standard.linkSources t [("num.lem", num), ("classes3.lem", body), ("client.lem", use)]).map fun d =>
    let b := d.development
    let info := inventory (d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq) (publicNames b.exports)
    let k := ["Classes3","TargetSpecific"]
    let fields := (info.classes.find? (·.path == k)).map fun c =>
      (c.methods.map Prod.fst, (info.context.carrierClass c).methods.map Prod.fst)
    let inactive := ["method_coq", "inst_coq", if t == .hol then "method_isa" else "method_hol"]
    (fields, inactive.all (fun x => b.world.vacant ["Classes3", x]), b.claims.map Claim.run)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let names := ["method_all","method_hol","method_isa","method_coq"]
  let selected := ["method_all", if t == .hol then "method_hol" else "method_isa"]
  let expected := (some (names, selected), true, [true, t == .isabelle, true, true])
  (observe t classes client).toOption == some expected

-- Any error in a hidden field still invalidates the instance. A
-- type-only reference cannot implement a selected field.
private def bad := [
  ("let method_coq = inst_coq", ""),
  ("let method_coq = inst_coq", "let method_hol = inst_hol"),
  ("let method_coq = inst_coq", "let method_coq = false"),
  ("let method_coq = inst_coq", "let {coq} method_coq = inst_coq"),
  ("val inst_coq : bool", "val inst_coq : nat"),
  ("let method_all _n = 0", "let method_all = inst_coq"),
  ("let method_isa _x = 1", "let method_isa _x = missing"),
  ("let method_isa _x = 1", "let method_isa _x = true")]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(observe t classes (client ++ "let escaped = method_coq true")).isOk &&
  bad.all fun (old, new) =>
    let changed := classes.replace old new
    changed != classes && (Surface.parseFileNamed "classes3.lem" changed).isOk &&
      !(observe t changed client).isOk

-- Field 1 moves to slot 0. Keep the ASCII spelling, type parameter,
-- default flag and prerequisite of a second class with the same shape.
private def defaults := "
class (C 'a)
  val {coq} first : 'a -> bool
  val second [`visible`] : 'a -> bool
end
default_instance forall 'a. (C 'a)
  let second x = false
  let first x = true
end
instance (C bool)
  let first x = false
  let second x = x
end
class (D 'a)
  val {coq} hidden : 'a -> bool
  val test : 'a -> bool
end
default_instance forall 'a. C 'a => (D 'a)
  let test = visible
  let hidden = first
end
"

private def useDefault := "
open import Defaults
val f : forall 'a. D 'a => 'a -> bool
let f x = test x
assert yes : f true
assert no : f false
assert fallback : f [true]
"

private def runDefault (t : Surface.Target) (body : String) :=
  (Standard.linkSources t [("defaults.lem", body), ("client.lem", useDefault)]).map fun d =>
    d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (runDefault t defaults).toOption == some [true, false, false] &&
    !(runDefault t (defaults.replace "C 'a =>" "")).isOk

end Silmaril.Logic.Lem.Classes.Adapter.TargetTests
