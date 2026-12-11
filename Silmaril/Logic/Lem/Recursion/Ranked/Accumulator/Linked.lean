module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
public import Silmaril.Logic.Lem.Library.Word.Bodies.Examples
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Accumulator.Linked

/-! # Reading the admitted source through the Word recurrence -/

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
open Library Word.Bodies

/-- The accumulator-first export solves the functional independently
checked in the Word site, even at a nonempty accumulator. -/
theorem fixed {base} (s : Word.Representation.Shapes (Scalar.types base)) (isa : Bool) :
    digitStep s (target isa) (value isa) = value isa :=
  Proofs.fixed s isa

theorem linked (isa : Bool) :
    value isa = fun a n => a.reverse ++ Word.BitSeq.digits n :=
  (digitStep_iff Word.Bodies.Examples.shapes _ _).mp (fixed _ isa)

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
