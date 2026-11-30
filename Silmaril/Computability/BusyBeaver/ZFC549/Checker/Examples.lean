module

import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Thms
meta import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Defs

namespace Silmaril.Computability.BusyBeaver.ZFC549.Checker

example : Formula.encode (.eq 0 0) = 0 := rfl
example : Formula.encode (.eq 1 0) = 1 := rfl
example : Formula.encode (.mem 0 0) = 2 := rfl

#guard decode 35201709282492 = (⟨17, 1, 0, 12⟩, 0)
#guard checkCandidate 35201709282492 ⟨0, 0⟩ = .hit ⟨1, 0⟩
#guard checkCandidate (pack ⟨16, 1, 0, 12⟩ 0) ⟨0, 0⟩ = .exhausted ⟨0, 0⟩
#guard checkCandidate (pack ⟨16, 1, 0, 12⟩ 0) ⟨0, pair 12 0⟩ = .hit ⟨1, 0⟩

-- The safety block increments a conclusion parameter equal to the original third parameter.
#guard checkCandidate (pack ⟨16, 0, 0, 0⟩ 0) ⟨0, pair 12 0⟩ = .hit ⟨1, 0⟩

-- An unsupported command is reported explicitly, even in the continuation.
#guard checkCandidate (pack ⟨16, 1, 0, 12⟩ (pack ⟨15, 0, 0, 0⟩ 0 + 1)) ⟨0, 0⟩ =
  .unsupported 15

end Silmaril.Computability.BusyBeaver.ZFC549.Checker
