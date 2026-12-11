module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Source
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Values
public import Silmaril.Logic.Lem.Recursion.Ranked.Digits

/-! # A decimal implementation in both native models

Factor the three arithmetic expressions out of the two upstream
loops. The preceding interpretation supplies no recursive function.
The resulting HOL4 constant agrees with both linked helper names.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Native.Examples
open Core Library Ranked Indreln.Binders

abbrev D := Scalar.types .unit
abbrev bytes : Ty 0 := .list Scalar.char
abbrev helper : Ty 0 := .arr .nat (.arr bytes bytes)

inductive Method : Scheme → Type
  | test : Method ⟨0, .arr .nat .bool⟩
  | next : Method ⟨0, .arr .nat .nat⟩
  | push : Method ⟨0, helper⟩

abbrev methods : Fragment := ⟨Method⟩
abbrev F := Data.fragment.sum methods

def imports : @Model D methods
  | _, .test, _ => fun (n : Nat) => n == 0
  | _, .next, _ => fun (n : Nat) => n / 10
  | _, .push, _ => fun (n : Nat) (xs : List UInt8) => Strings.digit n :: xs

def model : @Model D F := letI := D; Data.model.sum imports

def arms : Arms F .nat bytes bytes :=
  ⟨.app (global (.inr .test)) (.var 0), .var 0, .app (global (.inr .next)) (.var 0),
   .app (.app (global (.inr .push)) (.var 1)) (.var 0)⟩

def operator := arms.operator Hom.left

theorem solution : @Determines _ _ _ D operator model Fin.elim0 Strings.digits :=
  decimal arms (M := model) rfl Fin.elim0 id id (.refl _) (fun _ => beq_iff_eq)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

open HOL4.FromLem in
theorem named (V : Family.Vocabulary 0) (stem : String) (isa : Bool) :
    let d := definition V operator stem
    ∃ f, Digits.nat isa = some f ∧ Digits.natural isa = some f ∧
      HEq ((d.ref Fin.elim0).closed (d.expand (Family.parent V operator model Fin.elim0))) f :=
  ⟨_, Digits.nat_eq isa, Digits.natural_eq isa, expanded V solution stem⟩

theorem isabelle :
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToHOL.binding operator).model model Fin.elim0))
      (judgment operator) :=
  valid solution

open HOL4.FromLem.Family

/-- A candidate that ignores the key and always returns the suffix. -/
def skip (V : Vocabulary 0) : HOL4.Term (automatic V operator).sig [] (V.ground helper) :=
  .lam (V.ground .nat) (.lam (V.ground bytes) (.var .here))

private theorem differs {α β : Type} (a : α = Nat) (b : β = List UInt8) :
    ¬ HEq (fun (_ : α) (x : β) => x) Strings.digits := by
  subst α; subst β; intro h
  have bad := congrFun (congrFun (eq_of_heq h) 1) []
  simp [Strings.digits] at bad

theorem rejected (V : Vocabulary 0) :
    ¬ (HOL4.room _).Sat (.mk (parent V operator model Fin.elim0))
      (.eq (skip V) (.app (body V operator) (skip V))) :=
  fun h => differs (V.val (T := D) Fin.elim0 .nat) (V.val (T := D) Fin.elim0 bytes)
    ((hol4_fixed_iff solution (body V operator) (V.val _ helper) (body_agrees V operator model _) (skip V)).mp h)

end Silmaril.Logic.Lem.Recursion.Native.Examples
