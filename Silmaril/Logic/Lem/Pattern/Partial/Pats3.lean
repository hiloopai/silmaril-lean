module

public import Silmaril.Logic.Lem.Shallow.Targets
import Silmaril.Logic.Lem.Library.Standard.Numeral.Thms
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # A list let in Pats3 under the default coverage policy

Original binding in tests/backends/pats3.lem line 212 at
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Reduced imports. See NOTICES/Lem/LICENSE.
-/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Pats3
open Core Elaboration
open HOL4.FromLem.Family (Vocabulary)
open scoped Shallow

set_option maxRecDepth 48000
set_option Elab.async false

def files := lem_files% [
  "num.lem" => "class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
    val natFromNumeral : numeral -> nat
    instance (Numeral nat) let fromNumeral n = natFromNumeral n end
    val natAdd : nat -> nat -> nat
    class (NumAdd 'a) val (+) : 'a -> 'a -> 'a end
    instance (NumAdd nat) let (+) = natAdd end",
  "pervasives_extra.lem" => "include import Num",
  "pats3.lem" => "open import Pervasives_extra
let test33 = let [x] = [(2:nat)] in x + x"]

variable (isa : Bool)
def strict := files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)
def ref := (Shallow.value? (strict isa).development ["Pats3", "test33"] ⟨0, .nat⟩).get
  (by cases isa <;> lem_rfl)
def test33 : Nat := (ref isa).apply Fin.elim0

section
open Library.Standard.Numeral
attribute [local irreducible] strict

private def world := (locate (strict isa) fun
  | .definition key .. => key == ["Pats3", "test33"]
  | _ => false).get (by cases isa <;> lem_rfl)

private def fromRef := (Shallow.value? (strict isa).development op.key op.scheme).get
  (by cases isa <;> lem_rfl)
private def empty : TyEnv 0 := fun _ => ⟨Bool, false⟩
private def two := number (strict isa) (fromRef isa) (world isa) empty Fin.elim0 2

private abbrev plus := Library.Adapter.Symbol.scalar (.arithmetic .nat .add)
private def addRef := (Shallow.value? (strict isa).development plus.key plus.scheme).get (by cases isa <;> lem_rfl)
-- Apply the monomorphic addition reference at the substitution from the dictionary.
private def inst (δ : TyEnv 0) : TyEnv 0 :=
  letI := (strict isa).prepared.types
  fun i => (Fin.elim0 i : Ty 0).denote δ

private def add : Nat → Nat → Nat := (addRef isa).apply (inst isa empty)

private theorem sum : test33 isa = add isa (two isa) (two isa) := by cases isa <;> lem_rfl

private theorem literal : two isa = 2 :=
  number_eq _ _ (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _

private theorem standard_add : add isa = Nat.add :=
  plus.standardValue (strict isa) (addRef isa) (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) (inst isa empty)

theorem value : test33 isa = 4 := by rw [sum, literal, standard_add]

end

theorem saved : ((strict isa).development.world.bodyAt (ref isa).key).isSome := by cases isa <;> lem_rfl

theorem targets (B : Vocabulary 0) :
    (ref isa).readHOL4 (saved isa) B "test33" Fin.elim0 = (4 : Nat) ∧
    (ref isa).readIsabelle (saved isa) Fin.elim0 = (4 : Nat) :=
  ⟨((ref isa).readHOL4_eq ..).trans (value isa), ((ref isa).readIsabelle_eq ..).trans (value isa)⟩

end Silmaril.Logic.Lem.Pattern.Partial.Pats3
