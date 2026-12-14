module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Open.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples.Thms

/-! The countdown primitive can reveal a world hidden by stack-only equality. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples

open Recursive.Examples

abbrev counter := Recursive.forget identity concrete

/-- Leave the marker in place and push the flag testing the remaining counter. -/
def inspect : Arrow .general countdownTarget.sig [()] [(), ()] :=
  generalArrow (.cons (.prim (Premonoidal.Recursive.Examples.pushFlag.frame [()])) .nil)

end Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples
