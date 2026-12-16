module

import Silmaril.SSA.FreshRefill.Thms
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-! A temporary cell containing a private pointer on Neel Krishnaswami's heap. -/

namespace SSA.FreshRefill.Client

open Ref SSA.Std SepAlg

private noncomputable def cell : Assn (model ℕ) (.unit :: context (model ℕ) 2 []) :=
  (pt (.var .z) (.pop (S := sig) .ptr (.var (.s .z)))).wk

private theorem room : Available 2 cell := by
  rintro γ w δ B ⟨x, _, _, ⟨y, hy, _, ⟨rfl, _⟩, _⟩, _⟩
  have vacant : y ∉ w.dom := fun h =>
    hy (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Heap.dom_subset_supp w h)))
  refine ⟨.unit, _, rfl, _, Heap.join_single ?_ _⟩
  change (model ℕ).val (Γ := [.base .loc, .base .loc]) (.var .z) ((γ, x), y) ∉ w.dom
  rw [Model.val]
  exact vacant

example (w : Heap ℕ) : ¬ (model ℕ).M.Blocked ((introNames 2 cell).den .unit) w :=
  (available_iff equivariant noInvent Heap.w1 w2 cell).mp room .unit w

example {k : sig.LTy} (r : RTm (model ℕ) [] k .reg) (F : Assn (model ℕ) []) :
    AgreeReg (generate 2 (.inhale .unit cell (.exhale .unit cell.wk (liftTail 2 r).wk.wk))) r F := by
  apply cancel cell equivariant noInvent Heap.w1 w2 room _ r F
  rintro _ _ _ _ _ _ _ _ hu hv rfl rfl
  exact ⟨rfl, join_cancel hu hv⟩

end SSA.FreshRefill.Client
