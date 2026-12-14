module

public import Silmaril.Calculi.Forth.Control.Denotation.Defs
public import Silmaril.Calculi.Forth.Denotation.Tree.Thms

/-! # Forth events interpreted by λSSA primitive trees -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Elgot Isotope.LambdaSSA.Semantics

universe v
variable {α Φ W : Type} {E : Type v → Type v}

/-- Interpret a source primitive without changing the caller's world. -/
def liftPrimitive (raw : Interaction.Primitive E Φ α) :
    Erasure.Primitive (StateT W (ITree.Tree E)) Φ α :=
  fun f x => StateT.lift (raw f x)

/-- Fold all Forth requests, including structural stack operations.
With `Interaction.request`, only λSSA calls and their operands remain visible. -/
noncomputable def folded (input : Env α) (raw : Interaction.Primitive E Φ α)
    (ws : Program α Φ) (st : Store α W) : ITree.Tree E (Effects.Reply (Cell α) W) :=
  ITree.Interpret.fold (Forth.Denotation.eventHandler (minimal input (liftPrimitive raw)))
    (Forth.Denotation.code rules Forth.Denotation.request ws st)

end Silmaril.Calculi.Forth.Control.Denotation
