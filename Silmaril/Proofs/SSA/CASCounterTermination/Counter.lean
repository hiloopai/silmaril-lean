module

public import Silmaril.Proofs.SSA.CASCounterTermination.History
public import Silmaril.Proofs.SSA.CASCounterTermination.Tail

/-! Neel Krishnaswami's closed client takes one allocation and three CAS steps. -/

public section
namespace SSA.CASCounterTermination.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A]
    {m n : Mem A} {V U : RA.View A} {B : Finset A} {x : Val A} {k : ℕ}

private theorem after (m : Mem A) (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t) :
    Tail 3 (solo (first l (.num 0)) (V.set l t)) (wr m l t ht (.num 0) V)
      (V.set l (t + 2)) (m.insert l ⟨history V l t ht 2⟩) := by
  refine prepend (first_supp l) (first_eq l (.num 0)) (hit V l t ht m 0) ?_
  intro h₁
  refine prepend h₁ (loop_eq l (.num 0)) (miss V l t ht m) ?_
  intro h₂
  refine prepend h₂ (loop_eq l (.num 1)) (hit V l t ht m 1) ?_
  exact fun hr => finish hr rfl

private theorem allocated {d : Config A} (s : RPoolStep (Atomic.mach A) (initial V) m B d n) :
    ∃ l t, ∃ ht : 0 < t, B = {l} ∧ l ∉ supp m ∧ l ∉ supp V ∧
      Tail 3 d n (V.set l (t + 2)) (m.insert l ⟨history V l t ht 2⟩) := by
  obtain ⟨l, _, ⟨_, step, mem, sub, _⟩, _, _, rfl⟩ := (node_step supported start_eq).1 s
  obtain ⟨e, hm, _, hv, t, ht, rfl, rfl⟩ := RAV.alloc_mem step mem sub
  exact ⟨l, t, ht, e, hm, hv, after m V l t ht⟩

theorem total (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (initial V) m ∧
    ¬ RPoolDeadlocks9BA (Atomic.mach A) (initial V) m ∧
    ¬ RPoolDiverges (Atomic.mach A) (initial V) m := by
  refine ⟨Atomic.CASUse.counterUse_not_faults m V, node_settles supported start_eq ?_⟩
  intro B d n s
  obtain ⟨_, _, _, _, _, _, tail⟩ := allocated s
  exact tail.total

theorem exitsN_iff :
    RPoolExitsN9BA (Atomic.mach A) k (initial V) m B x U n ↔ k = 4 ∧ Outcome m V B x U n := by
  constructor
  · intro run
    cases run with
    | done done => exact (St.not_done_of_enabled (enabled supported start_eq) ⟨_, done⟩).elim
    | step s rest =>
      obtain ⟨l, t, ht, rfl, hm, hv, tail⟩ := allocated s
      obtain ⟨rfl, rfl, hx, e, h⟩ := tail.unique rest
      exact ⟨rfl, hx, l, t, ht, Finset.union_empty _, hm, hv, e, h⟩
  · rintro ⟨rfl, rfl, l, t, ht, rfl, hm, hv, rfl, rfl⟩
    have run := RPoolExitsN9BA.step (alloc l t ht hm hv) (after m V l t ht).run
    rwa [Finset.union_empty] at run

private theorem forget_count {c : Config A} (r : RPoolExitsN9BA (Atomic.mach A) k c m B x U n) :
    RPoolExitsV (Atomic.mach A) c m B x U n := by
  induction r with
  | done h => exact .done h
  | step s _ ih => exact .step s ih

theorem exitsV_iff :
    RPoolExitsV (Atomic.mach A) (initial V) m B x U n ↔ Outcome m V B x U n := by
  constructor
  · intro run
    obtain ⟨_, counted⟩ := run.exitsN
    exact (exitsN_iff.1 counted).2
  · exact fun endState => forget_count (exitsN_iff.2 ⟨rfl, endState⟩)

theorem heap (h : Outcome m V B x U n) :
    x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp m ∧ l ∉ supp V ∧ m.val l = none ∧
      (erase n).val l = some (.num 2) ∧ ∀ a ≠ l, n.val a = m.val a := by
  obtain ⟨hx, l, t, ht, hb, hm, hv, _, rfl⟩ := h
  refine ⟨hx, l, hb, hm, hv, FMap.val_eq_none (fun e => hm (m.dom_subset_supp e)), ?_,
    fun _ ne => FMap.val_insert_of_ne m ne _⟩
  rw [erase_val_some (FMap.val_insert_self ..)]
  exact congrArg some (congrArg Prod.fst (latest V l t ht 2).2.2)

theorem outcomes (m : Mem A) (V : RA.View A) :
    outR (Atomic.mach A) (initial V) m =
      some {o | ∃ B x U n, Outcome m V B x U n ∧ o = some (Res.mk B (x, n))} := by
  obtain ⟨safe, _, term⟩ := total m V
  rw [outR, ite_eq_right safe]
  congr 1
  ext o
  constructor
  · rintro (⟨B, x, n, run, e⟩ | ⟨div, _⟩)
    · obtain ⟨U, hr⟩ := run.exitsV
      exact ⟨B, x, U, n, exitsV_iff.1 hr, e⟩
    · exact (term div).elim
  · rintro ⟨B, x, U, n, post, e⟩
    exact .inl ⟨B, x, n, (exitsV_iff.2 post).exits, e⟩

theorem returns (m : Mem A) (V : RA.View A) :
    ∃ l, l ∉ supp m ∧ l ∉ supp V ∧
      RPoolExitsV (Atomic.mach A) (initial V) m {l} (.num 1) (V.set l 3)
        (m.insert l ⟨history V l 1 Nat.zero_lt_one 2⟩) := by
  obtain ⟨l, h⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) m ∪ supp V)
  simp only [Finset.mem_union, not_or] at h
  exact ⟨l, h.1, h.2, exitsV_iff.2 ⟨rfl, l, 1, Nat.zero_lt_one, rfl, h.1, h.2, rfl, rfl⟩⟩

end SSA.CASCounterTermination.Proofs
