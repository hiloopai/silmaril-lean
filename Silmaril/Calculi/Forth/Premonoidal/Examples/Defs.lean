module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Structural
public import Silmaril.Calculi.Forth.Typed.Examples.Thms

/-! # Pure duplication and two ordered state effects -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Examples
open Typed Concrete CategoryTheory

/-- Take only the minimal invocation of the existing duplication handler. -/
def duplicate : Prefix Typed.Examples.spec Id :=
  fun p e ok x => safeHandler Typed.Examples.primitive_safe p
    ⟨e, ok, [], (List.append_nil _).symm, (List.append_nil _).symm⟩ x

namespace EffectOrder

/-- Neither state operation requires a stack operand. -/
def spec : Spec Bool Bool Unit where
  cell _ _ := True
  lit _ := ()
  literal _ := trivial
  flag _ := True
  prim _ e := e = ⟨[], []⟩

def counter : Prefix spec (StateM Nat)
  | p, _, .refl _, xs => fun n => (xs, if p then n + 1 else n * 2)

noncomputable def tick (p : Bool) : ((stackLayout spec).lift (J (StateM Nat))).Arrow [] [] :=
  (model id counter).prim p ⟨[], []⟩ rfl

def word (p : Bool) : Finite spec (fun _ : Empty => none) [.prim p] [()] [()] :=
  .prim ⟨⟨[], []⟩, rfl, [()], rfl, rfl⟩

/-- A handler can typecheck and still overwrite a value in its frame. -/
def clobber : Handler spec Id
  | _, _, _, ⟨_, .refl _, u, .refl _, .refl _⟩, x =>
    match u, x with
    | [], xs => xs
    | _ :: _, xs => Data.cons ⟨false, trivial⟩ xs.pop.2

def fails : Prefix spec (Except Fault) := fun _ _ _ _ => .error .invalidOperand

end EffectOrder
end Silmaril.Calculi.Forth.Premonoidal.Examples
