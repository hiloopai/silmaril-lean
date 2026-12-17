module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Deadlock
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.N3

/-! # Exact RA outcomes of Neel Krishnaswami's typed N3 program -/

public section

namespace SSA.Refinement.ClosedOverPlus

open Designated.SC.Std RAV

/-- N3 allocates its own lock. Its input part is empty, so every initial
memory is an idle frame and every initial view works. -/
theorem n3 {A : Type} [DecidableEq A] [Infinite A] (V : RA.View A) (m : RAV.Mem A) :
    outRPlus (overT A).MR (St.init (Tree.forget ((dlProg (𝔸 := A)).den ())), Views.init V) m =
      some {none} :=
  Proofs.n3 V m

end SSA.Refinement.ClosedOverPlus
