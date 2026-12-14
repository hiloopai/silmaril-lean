module

public import Silmaril.Calculi.Forth.ToSSA.Integer.Defs
public import Silmaril.Calculi.Forth.ToSSA.Assignment
public import Silmaril.Calculi.Forth.Typed.Integer.Thms

/-! # Reference execution of compiled integer Forth -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA.Integer

open Typed Typed.Integer Isotope Isotope.LambdaSSA

instance (t : Kind) (a : Int) : Decidable (spec.cell t a) :=
  match t with
  | .num => isTrue trivial
  | .flag => inferInstanceAs (Decidable (a = -1 ∨ a = 0))

/-- All batch programs share the same integer primitives. Even the empty
dictionary suffices to interpret each opcode at its declared prefix. -/
def primitives (p : Concrete.Prim) (e : Effect Kind) (ok : spec.prim p e)
    (x : Stack spec e.input) : Id (Stack spec e.output) :=
  safeHandler (primitive_safe ⟨[], []⟩) p
    ⟨e, ok, [], (List.append_nil _).symm, (List.append_nil _).symm⟩ x

def instructions : Semantics.Erasure.Primitive Id (Op spec) Int :=
  assignment (· != 0) primitives .unit

/-- Expand and run without a machine budget. Check the supplied shape
before execution, then recover the output list. -/
def run? (text : String) (input : List Int := []) (i : Shape Kind := List.replicate input.length .num)
    (depth : Option Nat := none) : Option (List Int) := do
  let (o, t) ← compile? text i depth
  let x ← unpack spec i (pack input)
  let y ← unpack spec o (execute (m := Id) .unit instructions t (encode x))
  return y.val

end Silmaril.Calculi.Forth.ToSSA.Integer
