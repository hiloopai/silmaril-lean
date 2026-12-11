module

public import Silmaril.Logic.Lem.Recursion.Clauses.Linked
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Four original let rec jobs and their public exports

The root contains lines 1 and 226–232 of tests/backends/pats3.lem
at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Imports are reduced to the two relevant classes, natural operations and
instances from Num. See NOTICES/Lem/LICENSE.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Pats3
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

def files := lem_files% [
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end
class (NumAdd 'a) val (+) [`numAdd`] : 'a -> 'a -> 'a end
val natAdd : nat -> nat -> nat
instance (NumAdd nat) let (+) = natAdd end",
  "pervasives_extra.lem" => "include import Num",
  "pats3.lem" => "open import Pervasives_extra
let rec test41 (x:nat) y = x+y
let rec test42 ((x::_) as z) (y:nat) = x+y
let rec test43 ((x, y) as z) = ((x+y) : nat)

let rec test44 [] = 0
    and test45 x = x + (2:nat)
    and test44 (x :: xs) = test45 x + test44 xs"]

def sources := files.val.map (fun f => (f.filename, f.source))

/-- An ordinary client of the five public functions. -/
def client := "open import Pervasives_extra Pats3
let a = test41 3 6
let b = test42 [4; 7] 1
let c = test43 (1, 4)
let d = test44 []
let e = test44 [2; 4; 2]
let f = test45 11"

def observe {t reg w fs} (b : Build t reg w fs) : Check (List Nat) :=
  ["a", "b", "c", "d", "e", "f"].mapM fun x => do
    let some v := Shallow.value? b ["Client", x] ⟨0, .nat⟩ | reject default x
    return v.apply Fin.elim0

variable (isa : Bool)

def plan := (Shallow.success (Standard.prepare (target isa) files.val) (by cases isa <;> lem_rfl)).val

def policy : Elaboration.Rules :=
  Pattern.Partial.Parameter.rules (plan isa).patterns ((rules (target isa)).union (plan isa).rules rfl)
def usingParams : Adapter (policy isa) (plan isa).types :=
  (plan isa).parameterOver (Component.right (a := rules (target isa)) (b := (plan isa).rules) rfl) (adapter (plan isa))
def linked := files.link (policy isa) (plan isa).types (usingParams isa).hooks (by cases isa <;> lem_rfl)

attribute [local irreducible] plan linked

def std : Component (plan isa).rules (policy isa) (plan isa).types :=
  (Component.right (a := rules (target isa)) (b := (plan isa).rules) rfl).trans
    (Pattern.Partial.Parameter.component ..)

def add := (Shallow.value? (linked isa).development ["Pats3", "test41"] ⟨0, Sum.add⟩).get
  (by cases isa <;> lem_rfl)
def onList := (Shallow.value? (linked isa).development ["Pats3", "test42"] ⟨0, fn .nat Sum.step⟩).get
  (by cases isa <;> lem_rfl)
def pair := (Shallow.value? (linked isa).development ["Pats3", "test43"] ⟨0, .arr (.prod .nat .nat) .nat⟩).get
  (by cases isa <;> lem_rfl)
def fold := (Shallow.value? (linked isa).development ["Pats3", "test44"] ⟨0, Sum.fold⟩).get
  (by cases isa <;> lem_rfl)
def next := (Shallow.value? (linked isa).development ["Pats3", "test45"] ⟨0, Sum.step⟩).get
  (by cases isa <;> lem_rfl)

def test41 : Nat → Nat → Nat := (add isa).apply Fin.elim0
def test42 : List Nat → Nat → Nat := (onList isa).apply Fin.elim0
def test43 : Nat × Nat → Nat := (pair isa).apply Fin.elim0
def test44 : List Nat → Nat := (fold isa).apply Fin.elim0
def test45 : Nat → Nat := (next isa).apply Fin.elim0

end Silmaril.Logic.Lem.Recursion.Clauses.Pats3
