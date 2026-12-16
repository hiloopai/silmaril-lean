module

import Silmaril.Dwarf.Frame.Call.Thms

/-! # A fall-through call with a synthetic caller and callee -/

namespace Silmaril.Dwarf.Frame.CallTests

def cie : Cie := ⟨.w32, 1, -4, 8, [.cfa (.base 7 4), .column 8 (.offset (-4))]⟩
def fde : Fde := ⟨cie, 80, 10, []⟩
def desc : Description := ⟨24, 0, fde, fde.compile.toOption.get (by rfl)⟩
def frames : DebugFrame := ⟨[(0, cie)], [desc]⟩
def site : CallSite := ⟨30, 5, 80, 8, 1000, []⟩
def m : Machine :=
  ⟨.w32, fun r => if r = 7 then some 996 else none, fun a => if a = 996 then some 35 else none⟩

theorem linked : frames.Linked := by
  simp [DebugFrame.Linked, frames, desc, fde]
  rfl

theorem correct : frames.CorrectCall site 84 m :=
  (frames.checkCall_iff linked site 84 m _).mp rfl

example : frames.checkCall { site with size := 0 } 84 m = .error .invalidExtent := rfl
example : frames.checkCall { site with address := 2^32 - 5 } 84 m = .error .invalidExtent := rfl
example : frames.checkCall { site with target := 81 } 84 m = .error (.wrongTarget 81 80) := rfl
example : frames.checkCall { site with returnReg := 3 } 84 m =
    .error (.wrongReturnColumn 3 8) := rfl
example : frames.checkCall { site with size := 4 } 84 m =
    .error (.frame (.recovery (.columnMismatch 8 34 35))) := rfl
example : frames.checkCall site 90 m = .error (.frame .uncovered) := rfl
example : ({ frames with descriptions := [desc, desc] }).checkCall site 84 m =
    .error (.frame .ambiguous) := rfl

end Silmaril.Dwarf.Frame.CallTests
