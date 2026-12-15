module

public import Mathlib.Logic.Hydra
public import Mathlib.Data.Finset.Basic
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Measure

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Measure.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The measure of a pool of threads

The measure of a pool is the multiset of the ranks of its threads: `T.val.map Rk`, for the set `T`
of the threads and the rank `Rk i` of the thread `i`.  A step of the pool makes the measure smaller
for `Relation.CutExpand lt`, or for its transitive closure.

* `val_map_eq_cons`: the measure is the rank of one thread and the measure of the others.
* `map_update_erase`: a change of the rank of `i` does not change the measure of the others.
* `cutExpand_update`: one thread takes a step.
* `cutExpand_erase`: one thread is removed.
* `cutExpand_fork`: a thread is replaced by itself and a new thread, both below.
* `transGen_cutExpand_join`: a thread takes a step and another thread is removed.
* `wellFounded_transGen_cutExpand`: the transitive closure is well-founded if `lt` is.
-/

@[expose] public section

namespace SSA

variable {ι ρ : Type*} [DecidableEq ι] (lt : ρ → ρ → Prop) (Rk : ι → ρ) (T : Finset ι)

/-- The measure is the rank of one thread and the measure of the others. -/
theorem val_map_eq_cons {i : ι} (hi : i ∈ T) :
    T.val.map Rk = Rk i ::ₘ (T.erase i).val.map Rk :=
  proof_val_map_eq_cons Rk T hi

/-- A change of the rank of `i` does not change the measure of the other threads. -/
theorem map_update_erase (i : ι) (r' : ρ) :
    (T.erase i).val.map (Function.update Rk i r') = (T.erase i).val.map Rk :=
  proof_map_update_erase Rk T i r'

/-- One thread takes a step: its rank gets smaller. -/
theorem cutExpand_update {i : ι} {r' : ρ} (hi : i ∈ T) (h : lt r' (Rk i)) :
    Relation.CutExpand lt (T.val.map (Function.update Rk i r')) (T.val.map Rk) := by
  rw [val_map_eq_cons _ T hi, val_map_eq_cons Rk T hi, map_update_erase, Function.update_self,
    ← Multiset.singleton_add, ← Multiset.singleton_add]
  exact Relation.cutExpand_single_add h _

/-- One thread is removed. -/
theorem cutExpand_erase {j : ι} (hj : j ∈ T) :
    Relation.CutExpand lt ((T.erase j).val.map Rk) (T.val.map Rk) := by
  refine ⟨0, Rk j, fun _ h => absurd h (Multiset.notMem_zero _), ?_⟩
  rw [val_map_eq_cons Rk T hj, add_zero, add_comm, Multiset.singleton_add]

/-- A thread forks: it is replaced by itself and a new thread, both with a smaller rank. -/
theorem cutExpand_fork {i j : ι} {r' : ρ} (hi : i ∈ T) (hj : j ∉ T) (h : lt r' (Rk i)) :
    Relation.CutExpand lt
      ((insert j T).val.map (Function.update (Function.update Rk j r') i r')) (T.val.map Rk) :=
  proof_cutExpand_fork lt Rk T hi hj h

/-- A thread takes a step and another thread is removed. -/
theorem transGen_cutExpand_join {i j : ι} {r' : ρ} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j)
    (h : lt r' (Rk i)) :
    Relation.TransGen (Relation.CutExpand lt)
      ((T.erase j).val.map (Function.update Rk i r')) (T.val.map Rk) :=
  Relation.TransGen.tail
    (Relation.TransGen.single (cutExpand_update lt Rk (T.erase j) (Finset.mem_erase.2 ⟨hij, hi⟩) h))
    (cutExpand_erase lt Rk T hj)

/-- The transitive closure of `CutExpand lt` is well-founded if `lt` is. -/
theorem wellFounded_transGen_cutExpand (h : WellFounded lt) :
    WellFounded (Relation.TransGen (Relation.CutExpand lt)) :=
  (WellFounded.cutExpand (hr := h)).transGen

end SSA
