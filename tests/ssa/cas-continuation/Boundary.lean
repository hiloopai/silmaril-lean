module

import Silmaril.SSA.CASContinuation.Thms

/-! Two reasons step-for-step identity would be too strong.
These are action tests, without any claim of context typing. -/

open SSA SSA.Nom SSA.SepAlg SSA.RAV SSA.CASChoice
open scoped Pointwise SSA.ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

-- A literal fresh name can be used on one side only.
example (a : A) :
    (∃ V n, (machine A).ActStep ⟨.inl (.inl .alloc), (.num 0, RA.View.zero)⟩
      FMap.empty {a} (a, V) n) ∧
    ¬ (∃ V n, (machine A).ActStep ⟨.inl (.inl .alloc), (.num 0, RA.View.zero.set a 1)⟩
      FMap.empty {a} (a, V) n) := by
  constructor
  · let v : RA.View A := RA.View.zero
    let m := wr FMap.empty a 1 Nat.one_pos (.num 0) v
    refine ⟨v.set a 1, m, _, RAV.step_alloc _ v _, ⟨a, 1, Nat.one_pos, ?_, ?_, ?_, rfl⟩, ?_, ?_⟩
    · rw [FMap.supp_empty]; simp
    · rw [Val.supp_num]; simp
    · rw [RA.View.supp_zero]; simp
    · change {a} ⊆ supp (𝔸 := A) ((a, v.set a 1), m)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · rw [FMap.supp_empty]; exact Finset.disjoint_empty_right _
  · rintro ⟨_, _, _, hs, mem, sub, _⟩
    have zero := RA.View.ts_eq_zero (RAV.alloc_mem hs mem sub).2.2.2.1
    rw [RA.View.set_ts_self] at zero
    cases zero

private abbrev W (A : Type) := Atomic.StW A (Atomic.Counting.IFam A)

-- This family names no address. Its only possible reply is unit.
private def populated : Fam A PUnit.{1} (W A) where
  sat _ := {p | p.1.dom.Nonempty}
  fs := by
    refine ⟨∅, fun π _ _ => Set.ext fun w => ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change ((π⁻¹ • w.1).dom).Nonempty ↔ w.1.dom.Nonempty
    simp [Heap.smul_dom]

-- A raw ghost guard can see a live private cell, even without a pointer.
-- It cannot see a timestamp for a freed cell. This is a test of a single
-- action, not a separating well-typed program.
example (m : Mem A) (V : RA.View A) :
    (machine A).ActStep ⟨.inr (.observe .unit), (populated, V)⟩ m ∅ (.unit, V) m ↔
      m.dom.Nonempty := by
  have guard := Machine.withGhostT_observe_mem (El := Ref.TyDen (Std.base A))
    (M₀ := Atomic.heapW A (Atomic.Counting.IFam A)) Atomic.stW_w1 (s := .unit)
    (𝓟 := populated) (w := Atomic.eraseW _ m) (b := .unit)
  constructor
  · intro step
    obtain ⟨_, _, _, hit⟩ := (ghostMach_actStep_ghost Atomic.stW_w1 _ _ _).mp step
    obtain ⟨_, g, p, hj, a, ha⟩ := guard.mp hit
    have e : erase m = Heap.union g.1 p.1 := (Heap.join_iff.mp hj.1).2
    rw [← erase_dom m, e]
    exact ⟨a, Finset.mem_union_right _ ha⟩
  · intro nonempty
    refine (ghostMach_actStep_ghost Atomic.stW_w1 _ _ _).mpr ⟨rfl, rfl, rfl, guard.mpr ?_⟩
    refine ⟨by unfold Fam.Functional; intros; rfl, emp, _, join_comm (join_emp _), ?_⟩
    change (erase m).dom.Nonempty
    rwa [erase_dom]
