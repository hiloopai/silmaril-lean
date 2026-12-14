module

public import Silmaril.Calculi.Forth.ToSSA.Defs
public import Silmaril.Calculi.Forth.Typed.Integer.Defs

/-! # Checked integer Forth text to λSSA -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA.Integer

open Typed Typed.Integer Isotope Isotope.LambdaSSA

/-- Retain the inferred output shape alongside the λSSA term. The
optional bound limits dictionary expansion only. -/
def compile? (text : String) (i : Shape Kind := []) (depth : Option Nat := none) :
    Option (Shape Kind × Tm (Op spec)) :=
  (expand text i depth).map fun c => (c.output, compile c.code)

end Silmaril.Calculi.Forth.ToSSA.Integer
