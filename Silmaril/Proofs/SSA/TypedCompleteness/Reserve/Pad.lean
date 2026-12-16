module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Commute

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)

theorem free_ok : SEOp.free ≠ .ch := fun h => by cases h

variable {P : Assn (model N) Γ} (v : Tm sig .pure Γ A)

theorem pad : Eql P (.app .stoup v) (.op .alloc zero (.op .free (.var .z) (.app .stoup v.wk.wk))) := by
  have l : Block (N := N) A 0 0 (.app .stoup v) := .jump _
  have r : Block (N := N) A 2 1 (.op .alloc zero (.op .free (.var .z) (.app .stoup v.wk.wk))) :=
    .op .alloc _ alloc_ok (.op .free _ free_ok (.jump (d := 0) (n := 0) _))
  refine Core.one l r (Nat.zero_le _) ?_
  intro γ w _
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ : Finset N)
  obtain ⟨hw, hg⟩ := not_or.mp (Finset.mem_union.not.mp hx)
  have hl : Run (.app .stoup v) γ w ∅ ((model N).val v γ) w := ⟨(model N).M.not_faults_ret, .ret _ _⟩
  let addr : Tm sig .pure (X :: Γ) X := .var .z
  have he : (model N).M.Exits ((model N).act .free ((model N).val addr (γ, x)))
      (w.set x (.num 0)) ∅ .unit w := by
    simp only [addr, Model.val, Model.var]
    exact Existing.Proofs.act_exits (by rw [SSA.Std.step_free, Heap.set_dom,
      ite_eq_left (Finset.mem_insert_self ..), Heap.erase_set (fun h => hw (Heap.dom_subset_supp w h))]; rfl)
  have hr := step_run alloc_ok (zero_exit hw hg) (Finset.disjoint_singleton_left.mpr hg)
    (last_run free_ok he (Finset.disjoint_empty_left _) v.wk.wk)
  rw [Finset.union_empty, val_wk, val_wk] at hr
  refine compare_runs l r hl hr (Res.mk_congr ?_)
  intro y hy
  refine ⟨fun h => (Finset.notMem_empty _ h).elim, fun h => ?_⟩
  obtain rfl := Finset.mem_singleton.mp h
  rw [supp_prod, Finset.mem_union] at hy
  exact (hy.elim (fun h => hg (supp_val v γ h)) hw).elim

end SSA.TypedCompleteness.Reserve.Proofs
