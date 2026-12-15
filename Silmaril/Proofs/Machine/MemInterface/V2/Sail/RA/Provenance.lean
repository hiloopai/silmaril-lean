module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Laws

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type} {m : Mem} {s u : State T} {es : List (XEvent T)}

private theorem read_entry {a : Nat} {bs : List Byte} (h : readMem m a bs.length = some bs)
    {x : Nat} (hx : InSpan a bs.length x) : m x = entryByte a bs x := by
  induction bs generalizing a with
  | nil => simp [InSpan] at hx; omega
  | cons b bs ih =>
    simp only [List.length_cons, readMem] at h
    cases ha : m a <;> cases ht : readMem m (a + 1) bs.length <;> simp [ha, ht] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases eq : x = a
    · subst x
      simp [entryByte, ha]
    · rename_i head tail
      have next : InSpan (a + 1) tail.length x := by
        unfold InSpan at *
        simp only [List.length_cons] at hx
        omega
      rw [ih ht next]
      have idx : x - a = (x - (a + 1)) + 1 := by unfold InSpan at hx; omega
      simp [entryByte, idx, hx.1, next.1]

private structure Witness (m : Mem) (s : State T) : Prop where
  unique : (s.trace.filterMap Record.writeStamp).Nodup
  live : ∀ k ∈ s.trace.filterMap Record.writeStamp, s.history k ≠ none
  origin : ∀ k msg, s.history k = some msg →
    (k = 0 ∧ msg.data = m) ∨
      (0 < k ∧ ∃ t a bs, ⟨.store t a bs, fun _ => k⟩ ∈ s.trace ∧ msg.data = entryByte a bs)


private theorem Witness.readOnly (h : Witness m s) (hist : u.history = s.history)
    (r : Record T) (no : r.writeStamp = none) (trace : u.trace = s.trace ++ [r]) :
    Witness m u := by
  constructor
  · simpa [trace, no] using h.unique
  · simpa [trace, no, hist] using h.live
  · intro k msg eq
    rw [hist] at eq
    rcases h.origin k msg eq with ini | ⟨pos, t, a, bs, mem, data⟩
    · exact .inl ini
    · exact .inr ⟨pos, t, a, bs, by rw [trace]; exact List.mem_append_left _ mem, data⟩

variable [DecidableEq T]

private theorem Witness.step (h : Witness m s) {e : XEvent T} (st : Step s e u) :
    Witness m u := by
  cases st with
  | load => exact h.readOnly rfl _ rfl rfl
  | fence => exact h.readOnly rfl _ rfl rfl
  | store t a bs n pos fresh _ =>
    have new : n ∉ s.trace.filterMap Record.writeStamp := fun mem => h.live n mem fresh
    have tags : (store s t a bs n).trace.filterMap Record.writeStamp =
        s.trace.filterMap Record.writeStamp ++ [n] := by
      simp [store, Record.writeStamp]
    constructor
    · rw [tags, List.nodup_append]
      refine ⟨h.unique, by simp, ?_⟩
      intro k hk j hj eq
      exact new ((eq.trans (List.mem_singleton.mp hj)) ▸ hk)
    · intro k mem
      rw [tags, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · have ne : k ≠ n := fun eq => new (eq ▸ mem)
        simpa [store, ne] using h.live k mem
      · simp [store]
    · intro k msg eq
      by_cases same : k = n
      · subst k
        simp only [store, Function.update_self, Option.some.injEq] at eq
        subst msg
        exact .inr ⟨pos, t, a, bs, by simp [store], rfl⟩
      · simp only [store, Function.update_of_ne same] at eq
        rcases h.origin k msg eq with ini | ⟨pos, t', a', bs', mem, data⟩
        · exact .inl ini
        · exact .inr ⟨pos, t', a', bs', List.mem_append_left _ mem, data⟩

private theorem Witness.run (h : Execution Step s es u) (hs : Witness m s) : Witness m u := by
  induction h with
  | nil => exact hs
  | cons st _ ih => exact ih (hs.step st)

private theorem witnessed (h : Execution Step (initial m) es s) : Witness m s := by
  apply Witness.run h
  refine ⟨by simp [initial], by simp [initial], ?_⟩
  intro k msg eq
  simp [initial] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact .inl ⟨rfl, rfl⟩

/-- Modification stamps distinguish store occurrences even when the data agree. -/
theorem unique_stores (h : Execution Step (initial m) es s) :
    (s.trace.filterMap Record.writeStamp).Nodup := (witnessed h).unique

/-- Every byte in the reply comes from initialization or a store in the
strict prefix. The recorded source timestamp identifies that store. -/
theorem load_origin (h : Execution Step (initial m) es s)
    {t : T} {a : Nat} {bs : List Byte} (st : Step s (.load t a bs) u) :
    ∃ src, u = load s t a bs src ∧ ∀ x, InSpan a bs.length x →
      (src x = 0 ∧ m x = entryByte a bs x) ∨
      (0 < src x ∧ ∃ j b vs, ⟨.store j b vs, fun _ => src x⟩ ∈ s.trace ∧
        InSpan b vs.length x ∧ entryByte b vs x = entryByte a bs x) := by
  obtain ⟨src, next, reply, _⟩ := load_sources st
  refine ⟨src, next, fun x hx => ?_⟩
  have value := read_entry reply hx
  have present : entryByte a bs x ≠ none := fun hn => (entry_none ..).mp hn hx
  unfold atView at value
  cases eq : s.history (src x) with
  | none => simp [eq] at value; exact (present value.symm).elim
  | some msg =>
    simp only [eq, Option.bind_some] at value
    rcases (witnessed h).origin _ _ eq with ⟨zero, eq⟩ | ⟨pos, j, b, vs, mem, eq⟩
    · exact .inl ⟨zero, eq ▸ value⟩
    · rw [eq] at value
      exact .inr ⟨pos, j, b, vs, mem, by
        by_contra outside
        exact present (value.symm.trans ((entry_none ..).mpr outside)), value⟩

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
