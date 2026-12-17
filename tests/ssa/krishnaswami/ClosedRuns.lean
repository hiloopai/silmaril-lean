module

import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
import Silmaril.SSA.Refinement.NaturalOrder.Transfer
import Silmaril.SSA.Refinement.RunValidityBridge.Source

/-! Neel Krishnaswami's N6 fork/join, using his closed-run theorems at 990f4482
and Silmaril's independent proof of the N6 pool observations. -/

namespace SSA.ClosedRuns.Example

open Nom SepAlg Pool Refinement.NaturalOrder.N6
open scoped ProdAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "sem" => Std.Fml.sem
local notation "PartH" => Part ℕ (Heap ℕ) (Std.Fml ℕ)

local instance : SepAlg (Tok ℕ (Std.Fml ℕ)) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg PartH := NomSepAlg.toSepAlg ℕ

variable {l : ℕ} {D : Finset ℕ} {f w : Heap ℕ}

private theorem supported (hl : l ∈ D) : supp (Heap.single l (Val.num 0)) ⊆ D := by
  rw [Heap.supp_single, Val.supp_num]
  exact Finset.singleton_subset_iff.mpr hl

-- The child gets the zero cell and gives it back. The join contract would
-- also permit a one, in which case the parent would read an absent cell.
example {Q : Finset ℕ → Set (PUnit × PartH)} :
    ¬ (M).SafeDRev sem Q (fun _ => ∅) D (program l) (Heap.single l (.num 0), emp) :=
  not_safe

private theorem safe (hj : Join (Heap.single l (.num 0)) f w) :
    ¬ (M).withSched.Faults (run (St.init (program l).forget)) w := by
  have hl := Finset.mem_singleton_self l
  have hv := Refinement.RunValidity.Bridge.of_outbox (runs hl)
  exact SSA.SC.Pool.validRuns_not_faults Heap.w1 Std.mt_equivariantD16 hv (supported hl) hj

-- Supply a positive scheduler exit for immediate return.
private theorem returned (w : Heap ℕ) :
    (M).withSched.ExitsTo (run (St.init (Tree.ret PUnit.unit))) w
      (Res.mk ∅ (PUnit.unit, w)) := by
  apply (Machine.exitsTo_run_iff Std.mt_equivariantD16).2
  refine ⟨∅, PUnit.unit, w, .done ⟨?_, fun _ _ h => ?_⟩, rfl⟩
  · exact Tree.fs_val (s := ∅) (fun π _ => Tree.smul_ret π _)
  · change FMap.empty.val _ = some _ at h
    cases h

-- Move that exit to the fork/join. Names in the frame can be arbitrary.
private theorem reachable (hj : Join (Heap.single l (.num 0)) f w) :
    (M).withSched.ExitsTo (run (St.init (program l).forget)) w
      (Res.mk ∅ (PUnit.unit, w)) := by
  let D : Finset ℕ := insert l (supp f)
  have hl : l ∈ D := Finset.mem_insert_self _ _
  have hg : supp ((f, emp) : PartH) ⊆ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact Finset.subset_insert _ _
  have hk : supp ((Heap.single l (.num 0), emp) : PartH) ⊆ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact supported hl
  have hv := Refinement.RunValidity.Bridge.of_outbox (runs hl)
  have hr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.ret PUnit.unit)
      (Heap.single l (.num 0), emp) :=
    Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
      (Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) trivial)
  apply SSA.SC.Pool.ShowsFinS.exitsTo_closed_runs Heap.w1 Std.mt_equivariantD16
    Std.mt_noInventD16 hr hv (observations hl).2.fin (Finset.Subset.refl _)
    (fitsAt_closed ⟨hj, join_emp _⟩) hl hg hk
  rw [Tree.forget_ret]
  exact returned w

example (l : ℕ) :
    let w := Heap.single l (Val.num 0)
    ¬ (M).withSched.Faults (run (St.init (program l).forget)) w ∧
      (M).withSched.ExitsTo (run (St.init (program l).forget)) w (Res.mk ∅ (PUnit.unit, w)) :=
  ⟨safe (join_emp _), reachable (join_emp _)⟩

end SSA.ClosedRuns.Example

#print axioms SSA.SC.Pool.validRuns_not_faults
#print axioms SSA.SC.Pool.exitsTo_closed_iff_ends_runs
#print axioms SSA.SC.Pool.diverges_closed_iff_divAt_runs
#print axioms SSA.SC.Pool.blocked_closed_iff_stuckAt_runs
#print axioms SSA.SC.Pool.ShowsFinS.exitsTo_closed_runs
