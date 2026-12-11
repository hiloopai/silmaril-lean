module

public import Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join

/-! # Two-input schedules for the typed Peano blocks

Recover a predecessor before the recursive query. After the recursive
answer, multiplication uses an earlier producer of addition results.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled

open Core Generation Schedule

attribute [local instance] Peano.types

abbrev Query := Inputs Peano.types ternary Fin.elim0 0

def inputs (a b : Nat) : Query := triple (some a) (some b) none

def pred? : Nat → Option Nat
  | 0 => none
  | n+1 => some n

def four (a b p q : Nat) : Fin 4 → Nat := Fin.cases a (triple b p q)

def addCases (a b : Nat) : (k : Slot add) → Recipe Peano.types Fin.elim0 (clause add k) :=
  Fin.cases
    ⟨fun _ => true, if b = 0 then some (fun _ => a) else none, [], fun ρ => [ρ]⟩
    (Fin.cases
      ⟨triple true true false, (pred? b).map (fun n => triple a n 0), [⟨0, by decide⟩], fun ρ => [ρ]⟩
      (fun k => k.elim0))

def mulCases (earlier : Nat → Nat → List Nat) (a b : Nat) :
    (k : Slot mul) → Recipe Peano.types Fin.elim0 (clause mul k) :=
  Fin.cases
    ⟨fun _ => true, if b = 0 then some (fun _ => a) else none, [], fun ρ => [ρ]⟩
    (Fin.cases
      ⟨Fin.cases true (triple true false false), (pred? b).map (fun n => four a n 0 0),
       [⟨0, by decide⟩], fun ρ =>
         let v : Fin 4 → Nat := ρ
         (earlier (v 2) (v 0)).map (four (v 0) (v 1) (v 2))⟩
      (fun k => k.elim0))

def twoInputs {F : Fragment} {B : Block F ternary}
    (casesFor : (a b : Nat) → (k : Slot B) → Recipe Peano.types Fin.elim0 (clause B k)) :
    Planner Peano.types Fin.elim0 B := fun k q =>
  (q 0).bind fun a => (q 1).map fun b => casesFor a b k

abbrev addPlan := twoInputs addCases
abbrev mulPlan (earlier : Nat → Nat → List Nat) := twoInputs (mulCases earlier)

def given (_ : Fin 1) (q : Query) : Prop := (q 0).isSome ∧ (q 1).isSome

def rank (_ : Fin 1) (q : Query) : Nat := (q 1).getD (0 : Nat)

/-- Every genuine addition result is available. Final validation
rejects spurious candidates. -/
def Produces (earlier : Nat → Nat → List Nat) : Prop :=
  ∀ p a c, triple p a c ∈ add.denotes Peano.model Fin.elim0 0 → c ∈ earlier p a

def values {F : Fragment} {B : Block F ternary} (M : @Model Peano.types F)
    (ws : List (Witness Peano.types Fin.elim0 B 0)) : List Nat :=
  (ws.map (conclusion M)).map fun x => x 2

end Silmaril.Logic.Lem.Indreln.Examples.Arithmetic.Scheduled
