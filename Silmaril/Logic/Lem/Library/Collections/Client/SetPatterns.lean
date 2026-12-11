module

public import Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
public import Silmaril.Logic.Lem.Development.Source.Thms
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # The first pinned Set pattern assertion in the Standard mathematical model

Original SetType, constructors, family and assertion from rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd with reduced imports (NOTICES/Lem/LICENSE).
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
open Core Elaboration
open scoped Shallow

def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val empty : forall 'a. SetType 'a => set 'a\x20
val singleton : forall 'a. SetType 'a => 'a -> set 'a
let inline ~{ocaml;coq} singleton x = {x}
val set_case : forall 'a 'b. SetType 'a => set 'a -> 'b -> ('a -> 'b) -> 'b -> 'b
declare pattern_match inexhaustive set 'a = [ empty; singleton ] set_case
assert set_patterns_0: (
  match ({} : set nat) with
    | empty -> true
    | _ -> false
  end
)"]

noncomputable section

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def batch :=
  Shallow.success (Standard.linkFiles t files.val (profile := Standard.mathematical t))
    (by rcases on with rfl | rfl <;> lem_rfl)

def linked := Standard.Linked.mk (batch t on).val.1 ⟨files.val, files.property, (batch t on).val.2⟩

theorem linked_ok : Standard.linkSources t _ (profile := Standard.mathematical t) = .ok (linked t on) :=
  Standard.linkSources_of_files files.property (batch t on).property


def claim := Shallow.namedClaim (linked t on).development ["Set", "set_patterns_0"]
  (by rcases on with rfl | rfl <;> lem_rfl)

def goal := Shallow.namedObligation (linked t on).development ["Set", "set_patterns_0"]
  (by rcases on with rfl | rfl <;> lem_rfl)

theorem aligned : (goal t on).claim = (claim t on).claim.obligation := by
  rcases on with rfl | rfl <;> lem_rfl

/-- The guarded nullary pattern, followed by the wildcard. -/
def observe (b : Bool) : Bool := if (if b then true else false) then true else false

theorem view : (claim t on).claim.run =
    observe (Sets.cases (Sets.elements (fun _ : Nat => false)) true (fun _ => false) false) := by
  rcases on with rfl | rfl <;> lem_rfl

theorem set_patterns_0 : (goal t on).Holds := by
  rw [Shallow.NamedObligation.Holds, aligned]
  apply (Development.concrete_iff _).2
  simp [view, Sets.elements, Sets.cases_empty, observe]

end
end Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
