module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Defs

/-! Two recursive labels, two exits and two levels of iteration. -/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Example

open _root_.SSA

variable (S : Sig)

abbrev Bit : S.Ty := .sum .unit .unit
abbrev Labels : S.LTy := .prod (.arr .unit) (.arr .unit)

/-- The first block takes the second exit on a left tag. On a right
tag it transfers to the second block, which loops internally. -/
def blocks : LTm S [Bit S] (.prod (Labels S) (Labels S)) (.lab (Labels S)) :=
  .pair (.lam (.case (.var (.s .z)) (.app (.snd (.fst .stoup)) .unit)
    (.app (.snd (.snd .stoup)) .unit))) (.fix .stoup (.snd .stoup))

def nested : Reg S [Bit S] (Labels S) :=
  .app (.fst (.fix .stoup (blocks S))) .unit

def direct : Reg S [Bit S] (Labels S) :=
  .case (.var .z) (.app (.snd .stoup) .unit) (.app (.fix .stoup (.snd .stoup)) .unit)

end Silmaril.SSA.AssertionFlowcharts.Nested.Example
