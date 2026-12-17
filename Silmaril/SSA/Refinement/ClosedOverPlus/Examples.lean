module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Deadlock
public import Silmaril.SSA.Refinement.ClosedOverPlus.Switch
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.Refinement.ClosedOver.Examples
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Examples

/-! # Deadlock, return and stale read on Neel Krishnaswami's standard RA machine -/

public section

namespace SSA.Refinement.ClosedOverPlus

open Nom Designated.SC.Std RAV

variable {A : Type} [DecidableEq A] [Infinite A]

/-- N3 allocates its own lock. Its input part is empty, so every initial
memory is an idle frame and every initial view works. -/
theorem n3 (V : RA.View A) (m : RAV.Mem A) :
    outRPlus (overT A).MR (St.init (Tree.forget ((dlProg (𝔸 := A)).den ())), Views.init V) m =
      some {none} :=
  Proofs.n3 V m

/-- The switched outer equation computes a unique erased return for the
allocate–read–free program, leaving the initial heap unchanged. -/
theorem prog3_out (V : RA.View A) (m : RAV.Mem A) :
    closed (overT A) ((prog3 (𝔸 := A)).den ()) V m =
      some {some (some (Res.mk ∅ (Val.num 7, (overT A).erase m)))} :=
  Proofs.prog3_out V m

/-- The same SC-valid read and initial memory are faulting at the zero
view and fault-free at the current view. -/
theorem stale (l : A) :
    let R := overT A
    let h := Heap.single l (Val.num 0)
    closed R (SSA.Std.readRet l) .zero (R.lift h) = none ∧
      closed R (SSA.Std.readRet l) (R.vlift h) (R.lift h) ≠ none :=
  Proofs.stale l

end SSA.Refinement.ClosedOverPlus
