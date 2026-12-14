module

public import Silmaril.Calculi.Forth.Control.Denotation.Defs
public import Silmaril.Calculi.Forth.Denotation.Relational.Defs

/-! # Interpreting a relation on λSSA instructions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation

/-- All pairs of a result and a new world allowed by the source relation. -/
def powerset {α Φ W : Type} (rel : Instr α Φ W) :
    Isotope.LambdaSSA.Semantics.Erasure.Primitive (StateT W SetM) Φ α :=
  fun f x w => {y | rel f x w y.1 y.2}

end Silmaril.Calculi.Forth.Control.Denotation
