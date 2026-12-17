module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Deadlock
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Designated.Ref Designated.SC.Std RAV
open scoped Pointwise ProdAlg

theorem n3 {A : Type} [DecidableEq A] [Infinite A] (V : RA.View A) (m : RAV.Mem A) :
    outRPlus (overT A).MR (St.init (Tree.forget ((dlProg (𝔸 := A)).den ())), Views.init V) m =
      some {none} := by
  let q : LPart A (Heap A) (thr A).Fml := ((emp, emp), Obs.obs ⊤ ∅)
  have hv := cValidReg_validRuns (dlProg_valid (𝔸 := A)) PUnit.unit q ⟨rfl, rfl⟩
    (supp (PUnit.unit : (model A).env []) ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  exact deadlock_only (dlProg_deadlock PUnit.unit) hv ((overT A).curAt_emp V m)

end SSA.Refinement.ClosedOverPlus.Proofs
