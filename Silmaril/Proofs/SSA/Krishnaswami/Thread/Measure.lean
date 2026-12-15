module

public import Mathlib.Logic.Hydra
public import Mathlib.Data.Finset.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Measure.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {ι ρ : Type*} [DecidableEq ι] (lt : ρ → ρ → Prop) (Rk : ι → ρ) (T : Finset ι)

theorem proof_val_map_eq_cons {i : ι} (hi : i ∈ T) :
    T.val.map Rk = Rk i ::ₘ (T.erase i).val.map Rk := by
  rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_def.1 hi)]

theorem proof_map_update_erase (i : ι) (r' : ρ) :
    (T.erase i).val.map (Function.update Rk i r') = (T.erase i).val.map Rk :=
  Multiset.map_congr rfl fun _ hk =>
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hk)) _ _

theorem proof_cutExpand_fork {i j : ι} {r' : ρ} (hi : i ∈ T) (hj : j ∉ T) (h : lt r' (Rk i)) :
    Relation.CutExpand lt
      ((insert j T).val.map (Function.update (Function.update Rk j r') i r')) (T.val.map Rk) := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hrest : (T.erase i).val.map (Function.update (Function.update Rk j r') i r') =
      (T.erase i).val.map Rk := by
    rw [proof_map_update_erase]
    refine Multiset.map_congr rfl fun k hk => Function.update_of_ne ?_ _ _
    rintro rfl
    exact hj (Finset.mem_of_mem_erase (Finset.mem_def.2 hk))
  rw [Finset.insert_val_of_notMem hj, Multiset.map_cons, proof_val_map_eq_cons _ T hi,
    proof_val_map_eq_cons Rk T hi, hrest, Function.update_self, Function.update_of_ne hij.symm,
    Function.update_self]
  have h2 := (Relation.cutExpand_add_right ((T.erase i).val.map Rk)).2
    (Relation.cutExpand_double h h)
  rwa [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add,
    Multiset.singleton_add] at h2

end SSA
