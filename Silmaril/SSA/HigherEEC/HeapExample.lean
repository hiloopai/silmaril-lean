module

public import Silmaril.SSA.HigherEEC.HeapPrograms
import Silmaril.Proofs.SSA.HigherEEC.HeapPrograms

/-! # Repeating a cell update with a stored linear procedure -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural.Cell

open _root_.SSA (Sig)
open HeapSlice (pts)
open HeapLocal (Out)

noncomputable section

variable (A : Type) [DecidableEq A] [Infinite A]

/-- A single data sort for the step count. There are no primitive instructions. -/
abbrev countSig : Sig := ⟨Unit, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

def countInterp : _root_.SSA.EEC.Interp countSig (heapModel (pts A)) where
  base _ := ℕ
  pop f := f.elim
  eopD f := f.elim
  eopL f := f.elim

abbrev count : Ports countSig.Base := .one (.base ())
abbrev done : Ports countSig.Base := .one .unit

/-- Supply the heap effect through a higher-order variable of the program. -/
def repeatWrite (u : ℕ → ℕ) (n : ℕ) : Action (pts A) true PUnit :=
  heapRet (pts A) (countInterp A) (emptyEnv _) count done (runStored count done)
    (stored (pts A) (countInterp A) count (.branch done count)
      (countdown (pts A) (update A u)), n)

/-- Exactly n updates of the original cell. The result carries no fresh names. -/
theorem repeatWrite_run (u : ℕ → ℕ) (a : A) (m n : ℕ) :
    (repeatWrite A u n (a, .num m)).run = Out.ok ∅ (slot (pts A) PUnit.unit (a, .num ((u^[n]) m))) := by
  erw [repeatWrite, runStored_apply (pts A) (countInterp A) count done (countdown (pts A) (update A u)) n]
  exact Silmaril.Proofs.SSA.HigherEEC.HeapPrograms.writes A u a m n

theorem double_twice (a : A) :
    (repeatWrite A (2 * ·) 2 (a, .num 3)).run = Out.ok ∅ (slot (pts A) PUnit.unit (a, .num 12)) :=
  repeatWrite_run A (2 * ·) a 3 2

end
end Silmaril.SSA.HigherEEC.Structural.Cell
