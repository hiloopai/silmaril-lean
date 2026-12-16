module

public import Silmaril.SSA.Krishnaswami.Ord.Example.Thms
public import Silmaril.SSA.SSAOrdinary.Thms
public import Silmaril.SSA.SSAOrdinary.Regions.Thms
public import Silmaril.SSA.SSAOrdinary.Paper.Thms

/-! # Two unused jump permissions and a case matching both SSA rules -/

@[expose] public section

namespace SSA.Ord.OrdinaryExamples

open Example (sig)

/-- Every block can see both named blocks and the exit. -/
def wide : Iface sig [] [.unit] where
  N := [.unit, .unit]
  use _ := []
  bnd _ := []
  jmp _ := [.unit, .unit, .unit]
  useName _ _ x := nomatch x
  jmpName
    | _, _, .z => .blk .z
    | _, _, .s .z => .blk (.s .z)
    | _, _, .s (.s .z) => .exit .z

/-- Every block actually jumps only to the exit. -/
def exits : Prog wide where
  blk _ := .end_ (.br (.s (.s .z)) .unit)

/-- A nested terminator that may also be split into fresh blocks. -/
def testCase : Rgn sig [.sum .unit .unit] [.unit] :=
  .case (.var (ε := .pure) .z) (.br .z (.var .z)) (.br .z (.var .z))

/-- An atomic jump operand which is outside Figure 24. -/
def unitJump : Rgn sig [] [.unit] := .br .z .unit

end SSA.Ord.OrdinaryExamples
