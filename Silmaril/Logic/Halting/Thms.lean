module

public import Silmaril.Logic.Halting.Defs

@[expose] public section

namespace Silmaril.Logic.Halting

universe u v w

variable {P : Type u} {Q : Type w}

/-- Any accepted finite witness establishes operational halting. -/
theorem Computation.halts_of_accepts {C : Computation.{u, v} P} {p : P}
    {witness : C.Witness p} (h : C.accepts p witness) : C.Halts p := ⟨witness, h⟩

@[simp] theorem Computation.halts_reduct (f : P → Q) (C : Computation.{w, v} Q) (p : P) :
    (C.reduct f).Halts p ↔ C.Halts (f p) := Iff.rfl

@[simp] theorem Sentence.sat_halts (C : Computation.{u, v} P) (p : P) :
    Sentence.Sat C (.halts p) ↔ C.Halts p := Iff.rfl

@[simp] theorem Sentence.sat_nonhalts (C : Computation.{u, v} P) (p : P) :
    Sentence.Sat C (.nonhalts p) ↔ ¬ C.Halts p := Iff.rfl

/-- Sentences translate forwards along a problem map and computation models reduce backwards. -/
theorem Sentence.sat_map (f : P → Q) (C : Computation.{w, v} Q) (φ : Sentence P) :
    (φ.map f).Sat C ↔ φ.Sat (C.reduct f) := by cases φ <;> rfl

end Silmaril.Logic.Halting
