module

import Silmaril.SSA.RoundNames.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-! Clients of the public API on Neel Krishnaswami's standard SC heap. -/

open SSA SSA.Nom SSA.Pool SSA.Pool.PoolTraces.History SSA.SepAlg
open SSA.Pool.RoundNames SSA.Pool.RoundNames.Nested
open scoped Pointwise ProdAlg

private def names : Finset Nat := {0, 1, 2, 3}

-- Thread 0, two disjoint heap cells 1 and 2, remembered name 3.
example : Start (offer 2 3) names Tbl.nil 0 (point 1 (.num 0)) none none :=
  offer_start (by decide) (by decide) (by decide) (by decide)

example : EquivRet (machine Nat) meaning names (hide 1 3) (clear 1) (point 1 (.num 0)) :=
  equivalent (by decide) (by decide)

-- Before the observer supplies 3, even a finite series of acquisitions
-- and joins by that observer cannot reveal 3. The pool need not be idle.
example {z} (h : Along (machine Nat) meaning (offer 2 3) []
    (names, Cfg.one Tbl.nil 0 (hide 1 3) (point 1 (.num 0)) none, none) z) :
    ¬ Access meaning 3 z.2.1.toTbl ((offer 2 3).part z.2.2) := by
  intro read
  have ord := (equivalent (D := names) (x := 1) (w := 3) (by decide) (by decide)).1
  have start := offer_start (D := names) (t := 0) (x := 1) (y := 2) (w := 3)
    (by decide) (by decide) (by decide) (by decide)
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  have supply := leR_access Heap.w1 pers Designated.SC.Std.mt_noInvent ord (Finset.Subset.refl _)
    start (by simp [StopOk]) (offer_fit (by decide)) (target_apart (by decide) (by decide))
    (by decide) h read
  simp [Supplied, Stored, Tbl.nil] at supply

-- Nevertheless the lock can actually contain 3, with no live share,
-- even at the end of a history whose first outside event deposits 3.
example : ∃ a c d σ, Along (machine Nat) meaning (offer 2 3) [offered 2 3 c]
      (names, Cfg.one Tbl.nil 0 (hide 1 3) (point 1 (.num 0)) none, none) (d, σ, some c) ∧
    σ.lk.val a = some (.inl 1, .free (point 1 (.name 3))) ∧
    ∀ t ∈ σ.pool.dom, a ∉ (σ.part (key c (.inl 2)) (.thr t)).2.2.1.dom := by
  obtain ⟨a, b, c, d, σ, _, run, _, _, entry, _, absent⟩ :=
    at_disclosure (D := names) (t := 0) (w := 3) (x := 1) (y := 2) (by decide)
  exact ⟨a, c, d, σ, run, entry, fun t ht => absent _ (Cfg.thr_mem_slots.mpr ht) (by simp)⟩
