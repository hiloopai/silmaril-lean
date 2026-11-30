module

public import Silmaril.Logic.Institution.Room
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Halting sentences and their models

An instance of `Problem` identifies a typed program and its input, or another designated start.
A computation interpretation gives candidates for finite execution witnesses and a predicate
that accepts precisely the successful witnesses for that interpretation. A logic encoding can
interpret the same syntax in a model with a different witness domain. The executable semantics
of a specific machine is supplied by its adapter and designates the intended interpretation.
-/

@[expose] public section

namespace Silmaril.Logic.Halting

open CategoryTheory Institution

universe u v w

/-- Finite execution witnesses for each typed halting problem. The witness type and acceptance
relation are supplied by the computation profile, for example traces or fuel bounds. -/
structure Computation (Problem : Type u) where
  Witness : Problem → Type v
  accepts : (p : Problem) → Witness p → Prop

/-- Operational halting in an intended computation, given by the existence of an accepted
finite witness. For other interpretations this is existence in their own witness domain. -/
def Computation.Halts {Problem : Type u} (C : Computation.{u, v} Problem) (p : Problem) : Prop :=
  ∃ witness, C.accepts p witness

/-- Restrict an interpretation along a map of typed problems. -/
def Computation.reduct {P : Type u} {Q : Type w} (f : P → Q) (C : Computation.{w, v} Q) :
    Computation.{u, v} P where
  Witness p := C.Witness (f p)
  accepts p := C.accepts (f p)

/-- The positive and negative halting sentences about a designated problem. -/
inductive Sentence (Problem : Type u) : Type u
  | halts : Problem → Sentence Problem
  | nonhalts : Problem → Sentence Problem

/-- Rename the typed problem in a halting sentence. -/
def Sentence.map {P : Type u} {Q : Type w} (f : P → Q) : Sentence P → Sentence Q
  | .halts p => .halts (f p)
  | .nonhalts p => .nonhalts (f p)

/-- A model satisfies the negative sentence when it has no accepted witness for the problem. -/
def Sentence.Sat {P : Type u} (C : Computation.{u, v} P) : Sentence P → Prop
  | .halts p => C.Halts p
  | .nonhalts p => ¬ C.Halts p

/-- The halting room on a fixed type of problems, with discrete computation interpretations. -/
def room (P : Type u) : Room.{u, max u (v + 1), max u (v + 1)} :=
  ⟨Sentence P, Cat.of (Discrete (Computation.{u, v} P)), fun C φ => φ.Sat C.as⟩

end Silmaril.Logic.Halting
