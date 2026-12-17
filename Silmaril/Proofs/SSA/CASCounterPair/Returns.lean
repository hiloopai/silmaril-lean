module

public import Silmaril.Proofs.SSA.CASCounterPair.Exits

/-! Fresh witnesses for both races and the last-value projection. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A]
    {B : Finset A} {x : Val A} {m n : Mem A} {V U : RA.View A}

theorem heap (post : RAOutcome m V B x U n) :
    ∃ l a, B = {l, a} ∧ l ∉ supp m ∪ supp V ∧ a ∉ insert l (supp m ∪ supp V) ∧
      m.val l = none ∧ (erase n).val l = some (.num 2) ∧ ∀ b ≠ l, n.val b = m.val b := by
  obtain ⟨_, l, a, t, ht, hb, hl, ha, _, rfl⟩ := post
  have free : l ∉ m.dom := fun h => hl (Finset.mem_union_left _ (m.dom_subset_supp h))
  refine ⟨l, a, hb, hl, ha, FMap.val_eq_none free, ?_, fun _ ne => FMap.val_insert_of_ne m ne _⟩
  rw [erase_val_some (FMap.val_insert_self ..)]
  exact congrArg some (congrArg Prod.fst (CASCounterTermination.latest V l t ht 2).2.2)

theorem ra_returns_iff (m : Mem A) (V : RA.View A) :
    (∃ B n, RPoolExits (Atomic.mach A) (St.init (program A), Views.init V) m B x n) ↔
      x = .num 0 ∨ x = .num 1 := by
  constructor
  · rintro ⟨_, _, r⟩
    obtain ⟨_, run⟩ := r.exitsV
    exact (ra_exitsV_iff.1 run).1
  · intro hx
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) m ∪ supp V)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert l (supp (𝔸 := A) m ∪ supp V))
    exact ⟨_, _, (ra_exitsV_iff.2 ⟨hx, l, a, 1, Nat.zero_lt_one, rfl, hl, ha, rfl, rfl⟩).exits⟩

theorem sc_returns_iff (h : Heap A) :
    (∃ B g, (strong A).PoolExits (St.init (program A)) h B x g) ↔
      x = .num 0 ∨ x = .num 1 := by
  constructor
  · rintro ⟨_, _, r⟩
    exact (sc_exits_iff.1 r).1
  · intro hx
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) h)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert l (supp (𝔸 := A) h))
    exact ⟨_, _, sc_exits_iff.2 ⟨hx, l, a, rfl, hl, ha, rfl⟩⟩

omit [Infinite A] in
private theorem project (m : Mem A) (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t) :
    erase (m.insert l ⟨CASCounterTermination.history V l t ht 2⟩) = (erase m).set l (.num 2) := by
  rw [erase_insert]
  exact congrArg ((erase m).set l) (congrArg Prod.fst (CASCounterTermination.latest V l t ht 2).2.2)

theorem project_iff {d : ℕ} {g : Heap A} :
    (∃ U n, RPoolExitsN9BA (Atomic.mach A) d (St.init (program A), Views.init V) m B x U n ∧ erase n = g) ↔
      (strong A).PoolExitsN d (St.init (program A)) (erase m) B x g ∧ Disjoint B (supp m ∪ supp V) := by
  constructor
  · rintro ⟨_, _, run, rfl⟩
    obtain ⟨cost, hx, l, a, t, ht, rfl, hl, ha, _, rfl⟩ := ra_exitsN_iff.1 run
    have small : supp (𝔸 := A) (erase m) ⊆ supp m ∪ supp V :=
      (RAV.supp_erase_subset m).trans Finset.subset_union_left
    refine ⟨sc_exitsN_iff.2 ⟨cost, hx, l, a, rfl, fun e => hl (small e),
      fun e => ha (Finset.insert_subset_insert l small e), project m V l t ht⟩, ?_⟩
    exact Finset.disjoint_insert_left.2 ⟨hl, Finset.disjoint_singleton_left.2
      (fun e => ha (Finset.mem_insert_of_mem e))⟩
  · rintro ⟨run, fresh⟩
    obtain ⟨cost, hx, l, a, rfl, _, ha, rfl⟩ := sc_exitsN_iff.1 run
    obtain ⟨hl, hf⟩ := Finset.disjoint_insert_left.1 fresh
    have ok : a ∉ insert l (supp m ∪ supp V) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun eq => ha (eq ▸ Finset.mem_insert_self ..), Finset.disjoint_singleton_left.1 hf⟩
    exact ⟨_, _, ra_exitsN_iff.2 ⟨cost, hx, l, a, 1, Nat.zero_lt_one, rfl, hl, ok, rfl, rfl⟩,
      project m V l 1 Nat.zero_lt_one⟩

end SSA.CASCounterPair.Proofs
