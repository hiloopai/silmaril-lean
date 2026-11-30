module

public import Silmaril.Logic.Institution.Solving.Defs
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.Computability.PartrecCode

/-! Each sentence says that a partial recursive program diverges at input zero.
The unique model satisfies exactly the true nonhalting claims. The decision
problem below concerns singleton sets of these sentences. -/

@[expose] public section

namespace Silmaril.Logic.Institution.Solving.Nonhalting

open CategoryTheory
open Nat.Partrec (Code)

/-- The program terminates at the fixed input zero. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

/-- The only model satisfies a sentence when its program diverges. -/
def room : Room.{0, 0, 0} :=
  ⟨Code, Cat.of (Discrete Unit), fun _ c => ¬ Halts c⟩

/-- The constant institution on the unique signature. -/
def institution : Discrete Unit ⥤ Room.{0, 0, 0} :=
  (Functor.const (Discrete Unit)).obj room

/-- The obligation represented by a program code. -/
def sentences (c : Code) : Set room.Sen := {c}

theorem satisfiable_iff_not_halts (c : Code) : room.Satisfiable (sentences c) ↔ ¬ Halts c := by
  refine ⟨fun ⟨_, h⟩ => h c (Set.mem_singleton c), fun h => ⟨Discrete.mk (), ?_⟩⟩
  intro d hd
  exact (Set.mem_singleton_iff.mp hd : d = c).symm ▸ h

theorem unsatisfiable_iff_halts (c : Code) : room.Unsatisfiable (sentences c) ↔ Halts c := by
  simp only [Room.Unsatisfiable, satisfiable_iff_not_halts, not_not]

/-- A claimed output and the fuel bound under which it can be checked. -/
structure HaltWitness where
  fuel : Nat
  output : Nat

/-- Check by running Mathlib's bounded evaluator on the input code. -/
def checker : SoundChecker (fun c => room.Unsatisfiable (sentences c))
    (fun _ => HaltWitness) where
  check c w := c.evaln w.fuel 0 == some w.output
  sound {p w} h := by
    have result : w.output ∈ p.evaln w.fuel 0 := beq_iff_eq.mp h
    exact (unsatisfiable_iff_halts p).mpr (Part.dom_iff_mem.mpr ⟨_, Code.evaln_sound result⟩)

/-- Accept supplied evidence as a checked UNSAT answer, or return unknown. -/
def checkRefutation (c : Code) (w : HaltWitness) : room.CertifiedResult (sentences c) :=
  Room.checkUnsat sentences checker c w

/-- A search policy that tries one bound, passing any output to the checker.
Unknown conveys no semantic verdict. -/
def refuteWithin (c : Code) (fuel : Nat) : room.CertifiedResult (sentences c) :=
  (c.evaln fuel 0).bind fun output => checkRefutation c ⟨fuel, output⟩

end Silmaril.Logic.Institution.Solving.Nonhalting
