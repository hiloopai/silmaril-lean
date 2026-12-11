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

run_elab do
  for n in [``row?, ``check, ``ordered, ``length_eq, ``claim, ``complete, ``origin, ``targets, ``raw] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch
