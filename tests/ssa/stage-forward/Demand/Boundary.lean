module

import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import all tests.ssa.«stage-batch».Delayed
import all tests.ssa.«stage-batch».Heap
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-forward».Left
import all tests.ssa.«stage-link».Binding

/-! Departure before the first mark, on Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageForward.Client.Demand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open StageBatch.Example (demand watch wait y result sent send collect repeated waitPart)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev c := body true

private theorem label {π : FinPerm ℕ} (fixed : π 0 = 0) :
    π • (MvLbl.cont 0 y emp none : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y) = .cont 0 y emp none := by
  change MvLbl.cont (π 0) y (π • (emp : R)) none = _
  rw [fixed, NomSepAlg.smul_emp]

theorem named : demand.Named D := by
  refine ⟨fun π _ _ => (NomSepAlg.smul_emp π).symm, ?_, ?_, ?_, ?_⟩
  · rintro π hπ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, .inl ⟨rfl, label (hπ 0 (by decide))⟩⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · exact fun _ _ _ _ _ _ h => h.1 ▸ Finset.empty_subset _
  · rintro s _ _ _ _ _ _ sub _ ⟨_, _, _, rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact ⟨fun _ _ => rfl, fun _ hπ => label (hπ 0 (Finset.mem_union_left _
        (Finset.mem_union_left _ (sub (Finset.mem_singleton_self _)))))⟩
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro _ _ _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact Finset.empty_subset _

theorem laws : BackHyp M Std.Fml.sem demand (id : Y → Y) Heap.dom D :=
  StandardLazyBack.backHyp named (fun _ _ => rfl)

private theorem st : Start demand D Tbl.nil 0 emp none (.num 0) :=
  ⟨named, Finset.mem_singleton_self _, Tbl.supports_nil,
    by simp [supp_emp], (fun _ h => nomatch h), fun _ _ => rfl⟩

theorem returned : full true = result := by
  unfold full
  rw [exitLoop]

theorem departed : ¬ Active M Std.Fml.sem watch 0 (D, full true, wait) := by
  rw [returned]
  intro live
  obtain ⟨_, h⟩ := FMap.mem_dom_iff.mp (live _ (.step send) (.of_move collect repeated))
  have no : sent.pool.val 0 = none := FMap.val_erase_self _ _
  rw [no] at h
  cases h

theorem joined : SSA.Ve4af7af9.SC.Pool.LibJoinF M Std.Fml.sem demand D 1
    (D, full true, wait) (D, full true, .num 0) (full true) := by
  have sup : Supports (↑D : Set ℕ) (Tree.dagger c 0) := by
    unfold c
    rw [exitLoop]
    exact fun π _ => Tree.smul_ret π _
  exact SSA.Ve4af7af9.SC.Pool.libJoinF_start laws.w1 laws.equiv laws.noInv laws.pers laws.semEq
    subset_rfl (st.known sup) ⟨_, fit _⟩

theorem marks : Infs M Std.Fml.sem demand D (full true) (.num 0) := by
  have run : Infs M Std.Fml.sem watch D (full true) wait := by
    rw [returned]; exact .of_reach (.step send) (.of_move collect repeated)
  exact SSA.Ve4af7af9.SC.Pool.libJoinF_inf laws.w1 laws.equiv laws.noInv laws.pers laws.loc
    laws.semEq laws.tokNamed named joined run

theorem start : StageReader.Next M Std.Fml.sem demand Heap.dom J₀ J ∅ D c c id
    D Tbl.nil 0 0 emp none wait 1 (D, full true, .num 0) (full true) :=
  StageReader.initial (hyp true) (Finset.empty_subset _) (fun _ _ => Set.smul_set_univ) laws
    subset_rfl zero inside st ⟨_, fit _⟩ marks

/-- The disjunctive stage theorem applies without any premise about
lazy batches when a pending exit can still be collected and marked. -/
theorem progress :
    Infs M Std.Fml.sem demand D (full true) (.num 0) ∨
      StageReader.AfterMark M Std.Fml.sem demand Heap.dom J₀ J ∅ D c c id
        D 0 (D, full true, .num 0) :=
  advance start (hyp true) (compare true) (Finset.empty_subset _) (fun _ _ => Set.smul_set_univ)
    laws zero inside (fun live => (departed live).elim)

theorem equiv (K : Finset ℕ) (a : ℕ) (p : R) :
    EquivRet M Std.Fml.sem K (Tree.bind (c a) (Tree.rmap id)) (c a) p := by
  change EquivRet M Std.Fml.sem K (Tree.bind (Tree.ret (.inl y) : Code YN) (Tree.rmap id)) (Tree.ret (.inl y)) p
  rw [Tree.ret_bind]
  change EquivRet M Std.Fml.sem K (Tree.ret (.inl y) : Code YN) (Tree.ret (.inl y)) p
  exact EquivR.refl (ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => Set.mem_univ _))

theorem keeps : KeepsNames ∅ J₀ id :=
  fun _ _ _ => Finset.subset_union_right.trans Finset.subset_union_left

theorem apart (h k w : Heap ℕ) (join : Join h k w) : Disjoint h.dom k.dom :=
  (Heap.join_iff.mp join).1

abbrev fz : YN → Y := Sum.elim id (fun _ => y)

theorem forward : SSA.Vc314fd3e.SC.Pool.FwdHyp M Std.Fml.sem demand fz Heap.dom D
    (StageLink.Rs D J c id) (fun _ => False) (Sum.map id id) (Tree.go c) (StageLink.Jr D J) := by
  have he : ∀ (π : FinPerm ℕ) z, fz (π • z) = π • fz z := by intro π z; cases z <;> rfl
  have sub : (↑(∅ : Finset ℕ) : Set ℕ) ⊆ ↑D := Finset.coe_subset.mpr (Finset.empty_subset _)
  exact StageLink.fwdHyp ((hyp true).hcs.mono sub) ((hyp true).hτs.mono sub)
    (fun _ _ => Set.smul_set_univ) (StandardLazyBack.backHyp named he)
    (fun _ _ _ _ _ _ h => h.2.1.trans h.1.symm) (fun _ _ _ h => h)

theorem batchEq (n : ℕ) (pos : 0 < n) : Tree.rounds c n 0 = Tree.ret (.inl y) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ n => exact Tree.ret_bind (.inl y) (Sum.elim (fun z => Tree.ret (.inl z)) (Tree.rounds c n))

end
end SSA.Pool.StageForward.Client.Demand
