module

public import Silmaril.SSA.HeapTypicality.Examples.Defs
import Silmaril.SSA.HeapTypicality.Blocks.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Occupied
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity
import Silmaril.Proofs.SSA.HeapTypicality.Local
import Silmaril.Proofs.SSA.HeapTypicality.Graph

/-! The final heap alone forces all k private names to be observable. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std Silmaril.SSA.AssertionCompleteness Examples

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private theorem alloc_block (k : ℕ) :
    Block .unit k k (realize (model N) (allocate (Γ := Γ) k)) := by
  induction k generalizing Γ with
  | zero => exact .jump .unit
  | succ k ih =>
    have h := Block.op .alloc (Tm.pop (S := sig) (.num 0) .unit) nofun (ih (Γ := .base .loc :: Γ))
    rw [cost, Nat.add_comm 1] at h
    exact h

theorem alloc_total (k : ℕ) (P : Assn (model N) Γ) :
    Der (specs N) (effects N) (.reg .tot (.arr .unit .top .one)
      (realize (model N) (allocate k)) P Fx.detNb) := by
  induction k generalizing Γ with
  | zero => exact .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)
  | succ k ih =>
    let v : Tm sig .pure Γ (.base .val) := .pop (S := sig) (.num 0) .unit
    refine .subEffectReg (ε := Fx.detNb.both Fx.detNb) ?_ ?_
    · refine .conseq (.op (𝓔 := effects N) (f := SEOp.alloc) (F := P) (ε := Fx.detNb) v .unit ?_) ?_
      · exact ih _
      · exact fun _ w hw => ⟨emp, w, rfl, hw, join_comm (join_emp w)⟩
    · exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

private theorem alloc_step (k : ℕ) (γ : (model N).env Γ) (w : Heap N) (l : N)
    (hγ : l ∉ supp (𝔸 := N) γ) (hw : l ∉ supp (𝔸 := N) w) :
    (model N).M.Step ((realize (model N) (allocate (k + 1))).den γ) w {l}
      ((realize (model N) (allocate (Γ := .base .loc :: Γ) k)).den (γ, l)) (w.set l (.num 0)) := by
  let v : Tm sig .pure Γ (.base .val) := .pop (S := sig) (.num 0) .unit
  have hv : (model N).val v γ = Val.num 0 := by simp only [v, Model.val]; rfl
  have h := allocAt standard_specified w (.num 0) l hw (by simp [Val.supp_num])
  have hd := op_node (f := .alloc) v (realize (model N) (allocate (Γ := .base .loc :: Γ) k)) γ
  rw [hv] at hd
  refine ⟨⟨.inl SEOp.alloc, Val.num 0⟩, _, _, l, hd, h, Set.mem_singleton _, ?_,
    ⟨_, (realize (model N) (allocate (k + 1))).supports_den γ, Finset.disjoint_singleton_left.mpr hγ⟩,
    Finset.disjoint_singleton_left.mpr hw, rfl⟩
  change {l} ⊆ supp (𝔸 := N) (l, w.set l (.num 0))
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

theorem alloc_run (k : ℕ) (γ : (model N).env Γ) (w : Heap N) :
    ∃ B u, (model N).M.Exits ((realize (model N) (allocate k)).den γ) w B PUnit.unit u ∧
      B.card = k ∧ Disjoint B (supp γ) ∧ B ⊆ u.dom ∧ w.dom ⊆ u.dom := by
  induction k generalizing Γ w with
  | zero =>
    exact ⟨∅, w, .ret _ _, rfl, Finset.disjoint_empty_left _, Finset.empty_subset _, le_rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ ∪ supp w)
    obtain ⟨hγ, hw⟩ := not_or.mp (mt Finset.mem_union.mpr hl)
    obtain ⟨B, u, hx, hc, hd, hs, ht⟩ := ih (Γ := .base .loc :: Γ) (γ, l) (w.set l (.num 0))
    change Disjoint B (supp (𝔸 := N) (γ, l)) at hd
    rw [supp_prod] at hd
    rw [supp_name, Finset.disjoint_union_right, Finset.disjoint_singleton_right] at hd
    rw [Heap.set_dom] at ht
    refine ⟨{l} ∪ B, u, .step (alloc_step k γ w l hγ hw) hx, ?_, ?_, ?_, (Finset.subset_insert _ _).trans ht⟩
    · rw [Finset.singleton_union, Finset.card_insert_of_notMem hd.2, hc]
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hγ, hd.1⟩
    · exact Finset.union_subset (Finset.singleton_subset_iff.mpr (ht (Finset.mem_insert_self ..))) hs

theorem alloc_iff (k : ℕ) :
    (∃ Q : Assn (model N) [.unit, .base .loc], NoChoice Q ∧ Der (specs N) (effects N)
      (.eqReg (.arr .unit .top .one) (realize (model N) (allocate k)) (RTm.specTm .emp Q) .emp)) ↔
      k ≤ 1 := by
  have hp : Exact (Assn.emp (I := model N) (Γ := [])) := fun _ => Set.subsingleton_singleton
  have h := sound (alloc_total k (Assn.emp (I := model N) (Γ := [])))
  rw [normalizable_iff (alloc_block k) hp (local_of_typ (fun γ => (h γ).1.1))]
  refine ⟨fun hb => ?_, oneLive_of_le⟩
  obtain ⟨B, u, hx, hc, hd, hs, _⟩ := alloc_run k (N := N) (Γ := []) PUnit.unit emp
  have hl := hb _ _ rfl B _ u hx hd hc.le
  have hsub : B ⊆ supp (𝔸 := N) (PUnit.unit, u) := by
    rw [supp_prod]
    exact (hs.trans (Heap.dom_subset_supp u)).trans Finset.subset_union_right
  rwa [Finset.inter_eq_left.mpr hsub, hc] at hl

end SSA.HeapTypicality.Proofs
