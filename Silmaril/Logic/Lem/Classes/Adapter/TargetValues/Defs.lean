module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original target-specific class and an imported constrained client

The complete tests/backends/classes3.lem is from reMs Lem 3802cb04.
See NOTICES/Lem/LICENSE. The escaped space preserves the original
bytes. Num and Pervasives_extra are reduced to the numeral imports.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter.TargetValues
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "num.lem" => "
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
",
  "pervasives_extra.lem" => "include import Num",
  "classes3.lem" => "open import Pervasives_extra

class ( TargetSpecific 'a )\x20
  val method_all : 'a -> nat
  val {hol}      method_hol : 'a -> nat
  val {isabelle} method_isa : 'a -> nat
  val {coq}      method_coq : 'a -> nat
end

val inst_hol : bool -> nat
let {hol} inst_hol _ = 2

val inst_coq : bool -> nat
declare coq target_rep function inst_coq = `XXXX`

instance (TargetSpecific bool)
  let method_all _n = 0
  let method_hol = inst_hol
  let method_coq = inst_coq
  let method_isa _x = 1
end

",
  "client.lem" => "
open import Num Classes3
val call : forall 'a. TargetSpecific 'a => 'a -> nat
let {hol} call x = method_hol x
let {isabelle} call x = method_isa x
val own : bool -> nat
let own x = call x
val common : bool -> nat
let common x = method_all x
"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def project (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)

abbrev sig : Scheme := ⟨0, .arr .bool .nat⟩

def ownRef (isa : Bool) :=
  (Shallow.value? (project isa).development ["Client", "own"] sig).get (by cases isa <;> lem_rfl)

def commonRef (isa : Bool) :=
  (Shallow.value? (project isa).development ["Client", "common"] sig).get (by cases isa <;> lem_rfl)

/-- Call the target's second retained method through a qualified function. -/
def own (isa : Bool) : Bool → Nat := (ownRef isa).apply Fin.elim0

/-- Call the first method directly. -/
def common (isa : Bool) : Bool → Nat := (commonRef isa).apply Fin.elim0

def names (isa : Bool) := publicNames (project isa).development.exports

def declarations (isa : Bool) :=
  let d := project isa
  inventory (d.prepared.classes.readNotes (w := d.development.world)
    d.development.files.extension.rules_eq) (names isa)

/-- The required source constraint, including its canonical class
and the names of both fields at this target. -/
def signature (isa : Bool) : Qualified :=
  let a : Ty 1 := .arr (.param 0) .nat
  let c : Class := ⟨["Classes3", "TargetSpecific"],
    [("method_all", a), (if isa then "method_isa" else "method_hol", a)], false⟩
  ⟨⟨1, a⟩, [⟨c, 0⟩]⟩

def fields (isa : Bool) : Option (List String × List String) :=
  let info := declarations isa
  (info.classes.find? (·.path == ["Classes3", "TargetSpecific"])).map fun c =>
    (c.methods.map Prod.fst, (info.context.carrierClass c).methods.map Prod.fst)

end Silmaril.Logic.Lem.Classes.Adapter.TargetValues
