module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Powerset.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.SmallModel.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Thms

/-! # Two assignments for the existing typed self-call dictionary -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
open Typed CategoryTheory

abbrev Assignment := Model.Names (Powerset.layout spec Nat) sig

/-- Return the input stack and world immediately. -/
def identityNames : Assignment
  | _, _, .refl _ => 𝟙 _

/-- No finite result for any name or initial world. -/
def emptyNames : Assignment :=
  fun _ _ _ => Kleisli.Hom.mk (↾(fun _ _ => (∅ : Set _)))

/-- An interaction tree lives in a larger universe than the stack. -/
abbrev Tree (X : Type) := Elgot.ITree.Tree (Denotation.Event Bool Unit Nat) X

/-- Ask for a flag using only the world. The event reply chooses
whether to call again. No deeper stack cell is exposed. -/
def query (w : Nat) : Tree Bool :=
  Elgot.ITree.vis (.prim () ⟨[], w⟩) fun
    | .ok st => Elgot.ITree.ret (st.stack.headD false)
    | .error _ _ => Elgot.ITree.ret false

def pollHandler : Effects.HandlerM Tree Bool Unit Nat :=
  fun _ st => (fun flag => Effects.Reply.ok ⟨flag :: st.stack, st.world + 1⟩) <$> query st.world

noncomputable def pollPrefix : Concrete.Prefix spec (StateT Nat (SmallModel.Carrier Tree))
  | _, _, .refl _, x => fun w =>
    SmallModel.decode.symm ((fun flag => (x.push flag, w + 1)) <$> query w)

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples
