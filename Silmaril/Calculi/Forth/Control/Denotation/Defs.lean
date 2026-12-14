module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Semantics.ElgotMonads.Thms
public import Silmaril.Semantics.ITreeInterpret.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs

/-! # Interpreting the λSSA compiler's Forth instructions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Interaction (Transfer BlockInput splitTransfer)
open ITree.Interpret (bottom)

universe v
variable {α Φ W B : Type} {m : Type → Type v} [Monad m] [Iterate m]

/-- Undefined shapes in erased λSSA have no return. Use the chosen
silent loop of the base monad, at every world. -/
def bad : StateT W m B := fun _ => bottom

/-- Only source invocations perform primitive effects. Structural failures
and malformed operands use the same fallback as erased λSSA. -/
def minimal (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α) :
    Effects.HandlerM m (Cell α) (Prim Φ) W
  | .stack p, st => match p.apply input st.stack with
    | some xs => pure (.ok ⟨xs, st.world⟩)
    | none => bottom
  | .invoke f, ⟨.val x :: xs, w⟩ =>
    (instr f x).run w >>= fun (y, t) => pure (.ok ⟨.val y :: xs, t⟩)
  | .invoke _, _ => bottom

/-- Push a result above the untouched caller stack and retain the final world. -/
def valued (xs : List (Cell α)) (out : Value α × W) : Effects.Reply (Cell α) W :=
  .ok ⟨.val out.1 :: xs, out.2⟩

def tagged (xs : List (Cell α)) (out : Transfer α × W) : Effects.Reply (Cell α) W :=
  .ok ⟨.jump out.1.1 out.1.2 :: xs, out.2⟩

/-- The dispatcher used by erased λSSA after evaluating the entry region. -/
def dispatchBlocks {n : Nat} (body : BlockInput α n → StateT W m (Transfer α))
    (p : Transfer α) : StateT W m (Transfer α) :=
  Sum.elim pure (iter (fun x => body x >>= fun y => pure (splitTransfer n y)))
    (splitTransfer n p)

end Silmaril.Calculi.Forth.Control.Denotation
