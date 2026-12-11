module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch

example : requests .hol ["Num","rational_test28"] =
    [.claim ["Num","rational_test28"], .raw .negative] := by decide +kernel

example : requests .hol ["Num","rational_test29"] =
    [.claim ["Num","rational_test29"], .raw .reduced] := by decide +kernel

example : requests .isabelle ["Num","rational_test29"] = [.claim ["Num","rational_test29"]] :=
  by decide +kernel

example : requests .hol ["Num_extra","rational_test29"] = [.claim ["Num_extra","rational_test29"]] :=
  by decide +kernel

#guard selected ["Num_extra","integerOfString_test_1"] && !selected ["Num","int32FromInt64_1"] &&
  !selected ["String","integerOfString_test_1"]

example (label : String) : numerical ["Num",label] && numerical ["Num_extra",label] := by rfl

-- The ordered multiplication and both recursive guards affect the value.
private def square (flip : Bool) (missing : Nat) : Option Nat :=
  let p := fun n : Nat => (n % 2 == 0) != flip
  let check := fun n : Nat => if n == missing then none else
    (some ⟨p n, rfl⟩ : Option {b : Bool // p n = b})
  (Square.run? p check (fun x y : Nat => 10*x + y) 1 2 5).map Subtype.val

#guard square false 0 == some 362 && square true 0 == some 562 &&
  (square false 2).isNone && (square false 5).isNone

example : Arithmetic.Domain.int32.test .lt (-1#32) (0#32) = true ∧
    Arithmetic.Domain.int64.test .ge (0#64) (-1#64) = true := by decide +kernel

run_elab do
  for n in [``Square.observe?, ``Square.equation, ``Arithmetic.operand?, ``Reals.readTruth_eq, ``row?, ``check, ``ordered, ``length_eq, ``claim, ``complete, ``origin, ``targets, ``raw] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch
