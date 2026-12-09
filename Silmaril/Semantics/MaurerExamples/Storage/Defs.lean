module

public import Mathlib.Data.Set.Finite.Basic

/-! Admissible memories for an unbounded register bank with one Boolean flag. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerExamples.Bank

/-- Register indices are unbounded. Each valuation uses finitely many nonzero registers. -/
abbrev Registers := {r : Nat → Nat // {i | r i ≠ 0}.Finite}

/-- The distinguished cell `none` holds 0 or 1. Register `i` lives at `some i`. -/
def memories : Set (Option Nat → Nat) :=
  {v | (∃ b : Bool, v none = b.toNat) ∧ {i | v (some i) ≠ 0}.Finite}

abbrev State := ↥memories

def regs (s : State) : Registers := ⟨fun i => s.val (some i), s.property.2⟩

def flag (s : State) : Bool := s.val none == 1

def state (b : Bool) (r : Registers) : State :=
  ⟨fun m => m.elim b.toNat r.val, ⟨⟨b, rfl⟩, r.property⟩⟩

def zero : Registers := ⟨fun _ => 0, by simp⟩

def write (r : Registers) (i n : Nat) : Registers :=
  ⟨Function.update r.val i n, (r.property.insert i).subset (by
    intro j hj
    by_cases h : j = i <;> simp_all)⟩

end Silmaril.Semantics.MaurerExamples.Bank
