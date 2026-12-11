module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Shallow.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The uncovered input in two Boolean matches

Original declarations at tests/backends/pats3.lem:78 and 100,
rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
Reduced numeral imports. See NOTICES/Lem/LICENSE.
-/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.BooleanGap
open Core Elaboration
open scoped Shallow

set_option maxRecDepth 48000
set_option Elab.async false

def src := lem_files% ["num.lem" => "
  class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
  val natFromNumeral : numeral -> nat
  instance (Numeral nat) let fromNumeral n = natFromNumeral n end",
 "pats3.lem" => "open import Num
let test12 x y z =
  match (x,y,z) with
     (_,     false, true)  -> 1
   | (false, true,  _)     -> (2 : nat)
   | (_,     _,     false) -> 3
  end
let test15 x y z =
  match (x,y,z) with
     (_,     false, true)  -> 1
   | (false, true,  _)     -> 2
   | (_,     _,     false) -> (3 : nat)
  end"]

def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

variable (isa : Bool)

def plan := (Shallow.success (Standard.prepare (target isa) src.val) (by cases isa <;> lem_rfl)).val
def linked := src.link (plan isa).pointRules (plan isa).types (plan isa).pointHooks
  (by cases isa <;> lem_rfl)

abbrev signature : Scheme := ⟨0, .arr .bool (.arr .bool (.arr .bool .nat))⟩

/-- The last-row ascription is in test15, the middle-row ascription in test12. -/
def name (last : Bool) := if last then "test15" else "test12"

def ref (last : Bool) := (Shallow.value? (linked isa).development ["Pats3", name last] signature).get
  (by cases isa <;> cases last <;> lem_rfl)

/-- The three guards miss exactly the all-true triple in both matches. -/
theorem covered_iff (x y z : Bool) :
    ((y = false ∧ z = true) ∨ (x = false ∧ y = true) ∨ z = false) ↔
      (x,y,z) ≠ (true,true,true) := by cases x <;> cases y <;> cases z <;> decide

theorem strict_rejects :
    (Standard.linkFiles (target isa) src.val).mapError Surface.Diagnostic.message =
      .error "pattern coverage unproved" := by cases isa <;> lem_rfl

variable (last : Bool)

theorem saved : ((linked isa).development.world.bodyAt (ref isa last).key).isSome := by
  cases isa <;> cases last <;> lem_rfl

/-- The selected default on a miss is the point of the natural numbers. -/
theorem miss : (ref isa last).apply Fin.elim0 true true true = (0 : Nat) := by
  cases isa <;> cases last <;> lem_rfl

theorem miss_targets (B : HOL4.FromLem.Family.Vocabulary 0) :
    (ref isa last).readHOL4 (saved isa last) B (name last) Fin.elim0 true true true = (0 : Nat) ∧
    (ref isa last).readIsabelle (saved isa last) Fin.elim0 true true true = (0 : Nat) := by
  rw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq]
  exact ⟨miss isa last, miss isa last⟩

end Silmaril.Logic.Lem.Pattern.Partial.BooleanGap
