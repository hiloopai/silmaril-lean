module

public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Semantics.ITreeInterpret.Thms

/-! # Interpreting the primitive events of a Forth tree -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot

universe v

/-- Read an event without consulting the dictionary or the machine state. -/
def eventHandler {A P W : Type} {m : Type → Type v} (h : HandlerM m A P W) :
    ITree.Interpret.Handler (Event A P W) m
  | _, .prim p st => h p st

end Silmaril.Calculi.Forth.Denotation
