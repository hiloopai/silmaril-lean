module

public import Silmaril.SSA.RAModelBridge.Defs

public section

/-! Cache consistency and view well-formedness, including non-maximal writes. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg RA RAModelBridge.Memory
open scoped Pointwise ProdAlg
noncomputable section

variable {A : Type} {m : Memory A} {V U : View A}

theorem fits_le (hw : m.WF) (h : m.fits V) (x : A) : V.ts x ≤ m.clock.ts x :=
  (hw.last x).2 _ (h x)

theorem fits_sup [DecidableEq A] (h : m.fits V) (h' : m.fits U) : m.fits (V ⊔ U) := by
  intro x
  rw [View.sup_ts]
  rcases le_total (V.ts x) (U.ts x) with hx | hx
  · rw [max_eq_right hx]; exact h' x
  · rw [max_eq_left hx]; exact h x

private theorem single_last (v : Val A) (V : View A) :
    (Hist.empty.add 0 (v, V)).Last 0 := by
  refine ⟨by simp, fun t h => ?_⟩
  by_contra hn
  rw [Hist.add_msg_ne _ _ (by omega)] at h
  exact h rfl

theorem initial_wf (w : Heap A) : (Memory.initial w).WF := by
  refine ⟨fun _ => single_last _ _, ?_, fun _ _ => by simp [initial], ?_⟩
  · intro x v hv
    change w.val x = some v at hv
    exact ⟨.zero, by simp [initial, hv]⟩
  · intro x t v V e
    have ht := (single_last ((w.val x).getD (.num 0)) .zero).2 t
      (show ((initial w).log x).msg t ≠ none by rw [e]; exact Option.some_ne_none _)
    obtain rfl : t = 0 := by omega
    simp only [initial, Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.2]
    exact fun _ => by simp [initial]

variable [DecidableEq A]

theorem install_wf (hw : m.WF) (o : Owner A) (hV : m.fits V) : (m.install o V).WF := by
  refine ⟨hw.last, hw.value, fun p => ?_, hw.message⟩
  change m.fits (Function.update m.view o V p)
  by_cases h : p = o
  · rw [h, Function.update_self]; exact hV
  · rw [Function.update_of_ne h]; exact hw.owner p

theorem free_wf (hw : m.WF) (x : A) : (m.free x).WF := by
  refine ⟨hw.last, fun y v e => ?_, hw.owner, hw.message⟩
  change (m.heap.erase x).val y = some v at e
  rw [Heap.erase_val] at e
  split at e
  · cases e
  · exact hw.value y v e

theorem alloc_wf (hw : m.WF) (t x : A) (v : Val A) (hx : m.clock.ts x = 0) :
    (m.alloc t x v).WF := by
  have keep : ∀ V, m.fits V → (m.alloc t x v).fits V := by
    intro V hf y
    by_cases e : y = x
    · subst y
      have h := fits_le hw hf x
      have h0 : V.ts x = 0 := by omega
      simp [alloc, h0]
    · simpa [alloc, e] using hf y
  refine ⟨fun y => ?_, fun y b e => ?_, fun o => keep _ (hw.owner o), fun y n b U e => ?_⟩
  · by_cases h : y = x
    · subst y; simpa [alloc, hx] using single_last v (m.view (.inl t))
    · simpa [alloc, h] using hw.last y
  · by_cases h : y = x
    · subst y
      have hb : v = b := by simpa [alloc, Heap.set_val] using e
      exact ⟨m.view (.inl t), by simp [alloc, hx, hb]⟩
    · simp only [alloc, Heap.set_val, ite_eq_right h] at e
      simpa [alloc, h] using hw.value y b e
  · by_cases h : y = x
    · subst y
      simp only [alloc, Function.update_self] at e
      have hn := (single_last v (m.view (.inl t))).2 n (by rw [e]; exact Option.some_ne_none _)
      obtain rfl : n = 0 := by omega
      rw [Hist.add_msg_self] at e
      rw [← (Prod.mk.inj (Option.some.inj e)).2]
      exact keep _ (hw.owner _)
    · simp only [alloc, Function.update_of_ne h] at e
      exact keep _ (hw.message y n b U e)

theorem write_wf (hw : m.WF) (t x : A) (v : Val A) (n : ℕ) (hn : (m.log x).msg n = none) :
    (m.write t x v n).WF := by
  have ne : m.clock.ts x ≠ n := fun e => (hw.last x).1 (e ▸ hn)
  have keep : ∀ V, m.fits V → (m.write t x v n).fits V := by
    intro V hf y
    by_cases h : y = x
    · subst y
      have hne : V.ts x ≠ n := fun e => hf x (e ▸ hn)
      simpa only [write, Function.update_self, Hist.add_msg_ne _ _ hne] using hf x
    · simpa [write, h] using hf y
  have added : (m.write t x v n).fits ((m.view (.inl t)).set x n) := by
    intro y
    by_cases h : y = x
    · subst y; simp [write]
    · rw [View.set_ts_ne _ _ h]; exact keep _ (hw.owner _) y
  refine ⟨fun y => ?_, fun y b e => ?_, fun o => ?_, fun y k b U e => ?_⟩
  · by_cases h : y = x
    · subst y
      simp only [write, View.set_ts_self, Function.update_self]
      constructor
      · rcases le_total (m.clock.ts x) n with h | h
        · simp [max_eq_right h]
        · rw [max_eq_left h, Hist.add_msg_ne _ _ ne]; exact (hw.last x).1
      · intro k hk
        by_cases he : k = n
        · rw [he]; exact le_max_right _ _
        · rw [Hist.add_msg_ne _ _ he] at hk
          exact ((hw.last x).2 k hk).trans (le_max_left _ _)
    · simpa [write, h, View.set_ts_ne _ _ h] using hw.last y
  · by_cases h : y = x
    · subst y
      by_cases hi : m.clock.ts x < n
      · have hb : v = b := by simpa [write, hi, Heap.set_val] using e
        exact ⟨(m.view (.inl t)).set x n, by simp [write, max_eq_right hi.le, hb]⟩
      · simp only [write, ite_eq_right hi] at e
        simpa only [write, View.set_ts_self, max_eq_left (le_of_not_gt hi),
          Function.update_self, Hist.add_msg_ne _ _ ne] using hw.value x b e
    · have hy : m.heap.val y = some b := by
        by_cases hi : m.clock.ts x < n <;> simpa [write, hi, Heap.set_val, h] using e
      simpa [write, h, View.set_ts_ne _ _ h] using hw.value y b hy
  · change (m.write t x v n).fits (Function.update m.view (.inl t) ((m.view (.inl t)).set x n) o)
    by_cases h : o = .inl t
    · rw [h, Function.update_self]; exact added
    · rw [Function.update_of_ne h]; exact keep _ (hw.owner o)
  · by_cases h : y = x
    · subst y
      simp only [write, Function.update_self] at e
      by_cases he : k = n
      · rw [he, Hist.add_msg_self] at e
        rw [← (Prod.mk.inj (Option.some.inj e)).2]
        exact added
      · rw [Hist.add_msg_ne _ _ he] at e
        exact keep _ (hw.message x k b U e)
    · simp only [write, Function.update_of_ne h] at e
      exact keep _ (hw.message y k b U e)

omit [DecidableEq A] in
theorem ghost_heap (m : Memory A) (w : Heap A) : (m.ghost w).heap = w := by
  by_cases h : w = m.heap <;> simp [ghost, h, initial]

omit [DecidableEq A] in
theorem ghost_wf (hw : m.WF) (w : Heap A) : (m.ghost w).WF := by
  unfold ghost
  split
  · exact hw
  · exact initial_wf w

variable [Infinite A]

theorem access_wf {t : A} {a : (Sig A).Act} {B b m'} (hw : m.WF)
    (h : Access m t a B b m') : m'.WF := by
  cases h with
  | read _ _ e => exact install_wf hw _ (fits_sup (hw.owner _) (hw.message _ _ _ _ e))
  | write _ _ e => exact write_wf hw _ _ _ _ e
  | alloc _ _ e => exact alloc_wf hw _ _ _ e
  | free _ => exact free_wf hw _
  | choice _ | logical _ => exact ghost_wf hw _

variable {X : Type} [Nominal A X] {root : A} {c d : Config A X} {B : Finset A}

theorem move_wf {s s' : Scheduler A X} {m' : Memory A} (hw : m.WF)
    (hs : Move root s m B s' m') : m'.WF := by
  cases hs with
  | base _ h _ => exact access_wf hw h
  | fork | newlock | release => exact install_wf hw _ (hw.owner _)
  | join | acquire | destroy => exact install_wf hw _ (fits_sup (hw.owner _) (hw.owner _))
  | detach => exact hw

theorem run_wf (hw : c.mem.WF) (hr : Run root c B d) : d.mem.WF := by
  induction hr with
  | refl => exact hw
  | step hs _ ih => exact ih (move_wf hw hs.1)

theorem fault_iff (hw : c.mem.WF) :
    Fault root c ↔ (Std.model A).Mt.PoolFault c.pool c.mem.heap := by
  refine ⟨?_, Or.inl⟩
  rintro (hf | ⟨i, x, _, _, he⟩)
  · exact hf
  · exact (hw.owner (.inl (Pool.tid root i)) x (he _ le_rfl)).elim

end
end SSA.RAModelBridge.Proofs
