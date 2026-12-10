module

public import Silmaril.Logic.Lem.Library.Word.Thms
meta import Silmaril.Logic.Lem.Library.Word.Defs

namespace Silmaril.Logic.Lem.Library.Word.Tests

example (P : Profile) (a : HOL.Pointed) : P.width a ≠ 0 := Nat.ne_of_gt (P.positive a)

#guard widths.length == 312 && widths.eraseDups.length == 312
#guard (fixed 8 (by decide)).lookup "ty8" == some 8
#guard ["ty0", "ty08", "ty16", "ab8"].all fun s => ((fixed 8 (by decide)).lookup s).isNone
#guard ((fixed 258 (by decide)).lookup "ty258").isNone

example : Arithmetic.plus.run 255#8 2#8 = 1#8 := by decide
example : Arithmetic.signedDivide.run 128#8 255#8 = 128#8 := by decide
example : Arithmetic.signedDivide.run 249#8 2#8 = 253#8 := by decide
example : Arithmetic.unsignedDivide.run 249#8 2#8 = 124#8 := by decide
example : Compare.signedLess.run 255#8 0#8 ≠ Compare.unsignedLess.run 255#8 0#8 := by decide
example : Shift.arithmetic.run 128#8 9 = 255#8 ∧ Shift.right.run 128#8 9 = 0#8 := by decide
example : ofBl 3 [true, false, false, true] = 1#3 ∧ toBl 4#3 = [true, false, false] := by decide

private def first : Backend := .hol ⟨fun _ _ => 0⟩
private def last : Backend := .hol ⟨fun n _ => Fin.last n⟩

-- Widening the result exposes the ignored Isabelle high endpoint.
example : first.extract 4 1 2 255#8 = 3#4 ∧ Backend.isabelle.extract 4 1 2 255#8 = 15#4 := by decide
example : first.extract 4 5 3 255#8 = 0#4 := by decide

-- An oversized replacement shifts old bits on Isabelle. An undersized
-- one exposes the unspecified HOL4 coordinate outside the replacement.
example : first.update 8#4 0 0 0#2 = 8#4 ∧ Backend.isabelle.update 8#4 0 0 0#2 = 0#4 := by decide
example : first.update 0#4 0 2 1#2 ≠ last.update 0#4 0 2 1#2 := by decide

end Silmaril.Logic.Lem.Library.Word.Tests
