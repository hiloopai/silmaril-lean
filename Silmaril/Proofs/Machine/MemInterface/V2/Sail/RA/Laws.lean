module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

theorem entry_none (a : Nat) (bs : List Byte) (x : Nat) :
    entryByte a bs x = none ↔ ¬ InSpan a bs.length x := by
  unfold entryByte InSpan
  split
  · rw [List.getElem?_eq_none_iff]
    omega
  · simp_all

theorem read_congr {m u : Mem} {a n : Nat} (h : ∀ x, InSpan a n x → m x = u x) :
    readMem m a n = readMem u a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have tail := ih (a := a + 1) (fun x hx => h x (by unfold InSpan at *; omega))
    rw [readMem, readMem, h a (by unfold InSpan; omega), tail]

theorem advance_mono (v : View) (a : Nat) (bs : List Byte) (k x : Nat) :
    v x ≤ advance v a bs k x := by
  unfold advance
  split <;> omega

theorem acquire_mono (s : State T) (src v : View) (a n x : Nat) :
    v x ≤ acquire s src v a n x := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih => exact (ih (a + 1)).trans (Nat.le_max_right ..)

/-- All bytes of the imported release view are lower bounds, even outside the read. -/
theorem acquire_source (s : State T) (src v : View) {a n y : Nat}
    (hy : InSpan a n y) (x : Nat) :
    released s (src y) x ≤ acquire s src v a n x := by
  induction n generalizing a with
  | zero => unfold InSpan at hy; omega
  | succ n ih =>
    by_cases h : y = a
    · subst y
      exact Nat.le_max_left ..
    · exact (ih (a := a + 1) (by unfold InSpan at *; omega)).trans (Nat.le_max_right ..)

theorem acquire_le (s : State T) (src v : View) (a n x b : Nat)
    (hv : v x ≤ b) (hs : ∀ y, InSpan a n y → released s (src y) x ≤ b) :
    acquire s src v a n x ≤ b := by
  induction n generalizing a with
  | zero => exact hv
  | succ n ih =>
    exact max_le (hs a (by unfold InSpan; omega))
      (ih (a + 1) (fun y hy => hs y (by unfold InSpan at *; omega)))

variable [DecidableEq T] {s s' : State T} {t : T} {e : XEvent T}
    {a : Nat} {bs : List Byte}

/-- An acquire carries every source's past into the issuing thread. -/
theorem load_sources (h : Step s (.load t a bs) s') :
    ∃ src, s' = load s t a bs src ∧ readMem (atView s src) a bs.length = some bs ∧
      ∀ y, InSpan a bs.length y →
        s.view t y ≤ src y ∧ src y ≤ s.latest y ∧ s'.view t y = src y ∧
        ∀ x, released s (src y) x ≤ s'.view t x := by
  cases h with
  | load _ _ _ src data bounds =>
    refine ⟨src, rfl, data, fun y hy => ?_⟩
    refine ⟨(acquire_mono ..).trans (bounds y hy).1, (bounds y hy).2,
      by simp [load, hy], fun x => ?_⟩
    have imp := acquire_source s src (s.view t) hy x
    simp only [load, Function.update_self]
    split
    · exact imp.trans (bounds x ‹_›).1
    · exact imp

/-- A thread's byte views never decrease. -/
theorem view_mono (h : Step s e s') (u : T) (x : Nat) : s.view u x ≤ s'.view u x := by
  cases h with
  | store t a bs k _ _ _ =>
    by_cases ht : u = t
    · subst u
      simpa [store] using advance_mono (s.view t) a bs k x
    · simp [store, ht]
  | load t a bs src _ bounds =>
    by_cases ht : u = t
    · subst u
      have inc := acquire_mono s src (s.view t) a bs.length x
      simp only [load, Function.update_self]
      split
      · exact inc.trans (bounds x ‹_›).1
      · exact inc
    · simp [load, ht]
  | fence t =>
    by_cases ht : u = t <;> simp [fence, ht, join]

theorem latest_mono (h : Step s e s') (x : Nat) : s.latest x ≤ s'.latest x := by
  cases h with
  | store => exact advance_mono ..
  | load => exact le_rfl
  | fence => exact le_rfl

/-- The current-byte test suffices for replaying a read on a single heap. -/
theorem load_latest (h : Step s (.load t a bs) s')
    (seen : ∀ x, InSpan a bs.length x → s.latest x ≤ s.view t x) :
    readMem (finalMem s) a bs.length = some bs := by
  obtain ⟨src, _, data, bounds⟩ := load_sources h
  refine (read_congr (u := atView s src) ?_).trans data
  intro x hx
  obtain ⟨lo, hi, _⟩ := bounds x hx
  have eq := le_antisymm ((seen x hx).trans lo) hi
  simp only [finalMem, atView, eq]

theorem load_frame (h : Step s (.load t a bs) s') :
    s'.latest = s.latest ∧ finalMem s' = finalMem s := by
  cases h
  exact ⟨rfl, rfl⟩

theorem fence_frame (h : Step s (.fence t) s') :
    s'.latest = s.latest ∧ finalMem s' = finalMem s := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Both the stamp and the data of an untouched byte are preserved. -/
theorem store_frame (h : Step s (.store t a bs) s') {x : Nat} (hx : ¬ InSpan a bs.length x) :
    s'.latest x = s.latest x ∧ finalMem s' x = finalMem s x := by
  cases h with
  | store _ _ _ k _ fresh _ =>
    refine ⟨by simp [store, advance, hx], ?_⟩
    have none := (entry_none a bs x).mpr hx
    by_cases eq : s.latest x = k <;> simp [finalMem, atView, store, advance, hx, eq, none, fresh]

/-- If the writer knows the latest bytes, its store becomes latest on the whole span. -/
theorem store_latest (h : Step s (.store t a bs) s')
    (seen : ∀ x, InSpan a bs.length x → s.latest x ≤ s.view t x) :
    finalMem s' = writeMem (finalMem s) a bs ∧
      ∀ x, InSpan a bs.length x → s'.latest x ≤ s'.view t x := by
  have frame (x : Nat) := store_frame h (x := x)
  cases h with
  | store _ _ _ k _ _ later =>
    constructor
    · funext x
      by_cases hx : InSpan a bs.length x
      · have le := (seen x hx).trans (later x hx).le
        have ne : entryByte a bs x ≠ none := fun h => (entry_none ..).mp h hx
        cases hb : entryByte a bs x with
        | none => exact (ne hb).elim
        | some b => simp [finalMem, atView, store, advance, ite_eq_left hx, le, writeMem, hb]
      · simpa [writeMem, (entry_none ..).mpr hx] using (frame x hx).2
    · intro x hx
      have le := (seen x hx).trans (later x hx).le
      simp [store, advance, ite_eq_left hx, le, (later x hx).le]

/-- Removing provenance yields exactly the instruction word, including repetitions. -/
theorem trace_events {es : List (XEvent T)} (h : Execution Step s es s') :
    s'.trace.map Record.event = s.trace.map Record.event ++ es := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [ih]
    cases h <;> simp [store, load, fence]

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
