module

public import Silmaril.SSA.Krishnaswami.Thread.Seq.Thms
public import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Trees

/-! # Exact restoration is invisible in every fixed frame -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom Ref SepAlg SSA.Std HeapInterference
open scoped ProdAlg

local notation "M" => Model.Mt (model ℕ)
local notation "endTree" => (Tree.ret PUnit.unit : Code ℕ)

variable {k l : ℕ} {g w : Heap ℕ} {D : Finset ℕ} {r : Code ℕ}

private theorem restore_out (hr : Supports (↑D : Set ℕ) r) (j : Join (Heap.single k (.num 0)) g w) :
    (M).out (restore k r) w = (M).out r w := by
  have s := done_support k
  have eq := Machine.out_bind_congr mt_equivariant mt_noInvent
    (supp_restore (Finset.mem_singleton_self k) s) s
    (d := fun _ => r) (fun π f _ => hr π f) (fixed_refill k (some 0) 0 rfl j j)
  simpa only [restore, giveUp, takeBack, Tree.bind_assoc, Tree.ret_bind] using eq

private theorem drop_out (hr : Supports (↑D : Set ℕ) r) (hl : l ∈ w.dom) :
    (M).out (dropCell l r) w = (M).out r (w.erase l) := by
  have s : (M).step (freeA l) w = some {Res.mk ∅ (PUnit.unit, w.erase l)} := by
    exact (mt_step SEOp.free l w).trans ((Std.step_free l w).trans (ite_eq_left hl))
  exact Machine.out_op_bind_uniq mt_equivariant mt_noInvent (fun π f _ => hr π f) s

/-- The fixed frame may be arbitrarily large. Both orders have exactly
the outcome of returning with the second cell removed. -/
theorem fixed (j : Join (Heap.single k (.num 0)) g w) (hl : l ∈ g.dom) :
    (M).out (restore k (dropCell l endTree)) w = (M).out endTree (w.erase l) ∧
    (M).out (dropCell l (restore k endTree)) w = (M).out endTree (w.erase l) := by
  have hk := done_support k
  have hs := done_support l
  have hm := mem_dom_left (join_comm j) hl
  exact ⟨(restore_out (supp_drop (Finset.mem_singleton_self l) hs) j).trans (drop_out hs hm),
    (drop_out (supp_restore (Finset.mem_singleton_self k) hk) hm).trans
      (restore_out hk (join_comm (Heap.join_erase (join_comm j) hl)))⟩

/-- The sequential machine with arbitrary fixed heap frame, tokens
and obligation agrees on both region denotations at every input. -/
theorem sequential (γ : (model ℕ).env FreeGuard.ctx) {p q : LPart ℕ (Heap ℕ) (thr ℕ).Fml}
    (hp : p ∈ input.sat γ) (hj : Join p.1.1 g q.1.1) :
    ((M).seq (thr ℕ).Fml).out (Tree.forget (havocFirst.den γ)) q =
      ((M).seq (thr ℕ).Fml).out (Tree.forget (freeFirst.den γ)) q := by
  rw [input, ← liftA_star] at hp
  obtain ⟨a, b, ha, ⟨v, hb⟩, part⟩ := hp.1
  change a ∈ (((HeapInterference.cell ℕ (some 0)).wk (A := .unit)).fam γ.1).sat () at ha
  rw [family_eq] at ha
  change a = Heap.single γ.1.2 (.num 0) at ha
  rw [address, Std.val_var_z] at hb
  obtain ⟨_, j₁, j₂⟩ := join_assoc part hj
  rw [ha] at j₂
  rw [hb] at j₁
  obtain ⟨e, e'⟩ := fixed j₂ (mem_dom_left j₁ (mem_dom_single _ _))
  rw [den_havocFirst, den_freeFirst, Tree.forget_thrF, Tree.forget_thrF,
    Machine.out_seq mt_equivariant, Machine.out_seq mt_equivariant, e, e']

end SSA.ContextsComparison.FreeGuard.Proofs
