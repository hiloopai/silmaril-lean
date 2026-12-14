module

public import Silmaril.Calculi.Forth.ToSSA.Defs
public import Silmaril.Calculi.Forth.Control.Defs

/-! # Return the compiled stack at the first λSSA exit, then lower to Forth -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope

variable {A N P T Φ : Type} {S : Spec A P T}

def roundTrip {d : Dictionary A N P} {ws : Code A N P} {i o : Shape T}
    (f : Finite S d ws i o) : Control.Program A (Op S) :=
  Control.entry (.br 0 (compile f))

/-- The graph of successful instruction replies for relational λSSA. -/
def succeeds (instr : Φ → Value A → Except Fault (Value A)) : Control.Instr A Φ Unit :=
  fun p a _ b _ => instr p a = .ok b

/-- The reverse compiler's option-valued interface forgets the fault tag. -/
def partialOp (instr : Φ → Value A → Except Fault (Value A)) : Control.Op A Φ Unit :=
  fun p a _ => (instr p a).toOption.map fun b => (b, ())

end Silmaril.Calculi.Forth.ToSSA
