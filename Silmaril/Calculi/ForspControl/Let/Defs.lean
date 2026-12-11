module

public import Silmaril.Calculi.ForspControl.Defs
public import Silmaril.SSA.Isotope.Bridge.IterSSA.Thms

/-! # The native let-family compilers to Forsp -/

@[expose] public section
namespace Silmaril.Calculi.ForspControl

open Silmaril.Isotope
open Silmaril.Isotope.Morphism

variable {α ν Φ : Type} {n : Nat}

/-- Use the native CPS translation with a fresh return at exit zero.
Unwrap that exit so the stack result is the source value. -/
def letIter (t : LetIter.LocallyNameless.Tm ν Φ n) (vars : IterSSA.Vars ν n) : Code α Φ :=
  region 0 (IterSSA.compile t vars (.br 0 (.var 0))) ++ [callOp .payload]

def letCase (t : LetCase.LocallyNameless.Tm ν Φ n) (vars : IterSSA.Vars ν n) : Code α Φ :=
  letIter (CaseIter.embed t) vars

def letSeq (t : LetSeq.LocallyNameless.Tm ν Φ n) (vars : IterSSA.Vars ν n) : Code α Φ :=
  letCase (SeqCase.embed t) vars

end Silmaril.Calculi.ForspControl
