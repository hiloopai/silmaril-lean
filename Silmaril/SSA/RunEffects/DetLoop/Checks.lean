module

public import Silmaril.SSA.RunEffects.DetLoop.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Checks

/-! A client of the independent proof of Neel Krishnaswami's DetLoop.
Allocation makes fresh addresses and can feed them back as loop states. -/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- At each iteration the fresh address can become the next state or
leave the loop. Only the initial address is reserved. No name of
the starting part is required to belong to that reservation. -/
theorem allocLoop (back : Bool) (x : A) (p : Part A (Heap A) (thr A).Fml) :
    Pool.DetR (model A).Mt (thr A).sem {x}
      (Tree.dagger (fun i => (allocBody back i).thrF) x) p :=
  Proofs.allocLoop back x p

end SSA.RunEffects.DetLoop
