module

public import Silmaril.SSA.AssertionPowerset.Framed.Thms

/-! # Neel Krishnaswami's concrete powerset heap (§§6.1–6.3)

Allocation ranges over the complement of the domain. A location stored
as a value or returned earlier is eligible if it has no cell.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB

/-- Finite partial maps for arbitrary values and locations. -/
structure Heap (L V : Type) where
  get : L → Option V
  finite : {l | get l ≠ none}.Finite

namespace Heap

variable {L V : Type}

def empty : Heap L V := ⟨fun _ => none, by simp⟩

/-- Pointwise disjoint union. -/
def Union (a b c : Heap L V) : Prop :=
  ∀ l, (a.get l = none ∧ c.get l = b.get l) ∨ (b.get l = none ∧ c.get l = a.get l)

def merge (a b : Heap L V) : Heap L V :=
  ⟨fun l => a.get l <|> b.get l, (a.finite.union b.finite).subset (by
    intro l hl
    by_cases he : a.get l = none
    · right; simpa [he] using hl
    · exact Or.inl he)⟩

variable [DecidableEq L]

def put (h : Heap L V) (l : L) (v : Option V) : Heap L V :=
  ⟨Function.update h.get l v, (h.finite.insert l).subset (by
    intro i hi
    by_cases e : i = l
    · exact Or.inl e
    · right; simpa [Function.update_of_ne e] using hi)⟩

def cell (l : L) (v : V) : Heap L V := empty.put l (some v)

def read (l : L) : Beh (Heap L V) V := fun h =>
  match h.get l with
  | none => ⊤
  | some v => Catastrophic.pure (v, h)

def write (l : L) (v : V) : Beh (Heap L V) Unit := fun h =>
  match h.get l with
  | none => ⊤
  | some _ => Catastrophic.pure ((), h.put l (some v))

def free (l : L) : Beh (Heap L V) Unit := fun h =>
  match h.get l with
  | none => ⊤
  | some _ => Catastrophic.pure ((), h.put l none)

def alloc (v : V) : Beh (Heap L V) L := fun h =>
  Catastrophic.defined {p | h.get p.1 = none ∧ p.2 = h.put p.1 (some v)}

end Heap

end Silmaril.SSA.AssertionPowerset
