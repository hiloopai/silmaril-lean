module

public import Silmaril.Machine.BNIL.VeIRTrace
public import Silmaril.Proofs.Machine.BNIL.Plan
public import Silmaril.Proofs.Machine.BNIL.Wire

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIRCore VeIR.Plan

/-- The occupied triples identify every source event in order. The remaining
    capacity is initialized too, since the fixed-width return reads it all. -/
structure TraceAt (h : Heap) (count capacity : Nat) (calls : List Invocation)
    (events : Array MemEvent) : Prop where
  count_eq : h count = some events.size.toUInt64
  data : ∃ words padding, TracePrefix calls events words ∧
    (words ++ padding).length = 3 * capacity ∧
    ∀ j, j < 3 * capacity → h (count + 1 + j) = (words ++ padding)[j]?

variable {h out : Heap} {count capacity size : Nat} {calls : List Invocation} {events : Array MemEvent}

theorem TraceAt.empty (calls : List Invocation) (zero : h count = some 0)
    (blank : ∀ j, j < 3 * capacity → h (count + 1 + j) = some 0) :
    TraceAt h count capacity calls #[] := by
  refine ⟨zero, [], List.replicate (3 * capacity) 0, TracePrefix.empty calls, by simp, ?_⟩
  intro j hj
  simp [blank j hj, hj]

theorem TraceAt.congr (ht : TraceAt h count capacity calls events)
    (eq : ∀ j, count ≤ j → j < count + 1 + 3 * capacity → out j = h j) :
    TraceAt out count capacity calls events := by
  obtain ⟨words, padding, pref, slots, reads⟩ := ht.data
  refine ⟨(eq count (by omega) (by omega)).trans ht.count_eq, words, padding, pref, slots, ?_⟩
  exact fun j hj => (eq _ (by omega) (by omega)).trans (reads j hj)

theorem TraceAt.bound (ht : TraceAt h count capacity calls events) : events.size ≤ capacity := by
  obtain ⟨_, _, pref, slots, _⟩ := ht.data
  rw [List.length_append, pref.length] at slots
  omega

theorem eval_hasRoom (ht : TraceAt h count capacity calls events)
    (fits : count + 1 + 3 * capacity ≤ size) (small : size < 2^60) :
    (hasRoom count capacity).eval h = .ok (truth (events.size < capacity)) := by
  have he := ht.bound
  have hc := eval_cell (by omega) ht.count_eq
  simp only [hasRoom, Scalar.eval, hc, eval_num, bind, Except.bind, pure, Except.pure,
    evalPred, UInt64.lt_iff_toNat_lt, toNat_word (show events.size < 2^64 by omega),
    toNat_word (show capacity < 2^64 by omega)]

private theorem trace_field_eval {n : Nat} (hc : h count = some n.toUInt64)
    (limit : count < 2^64) (field : Nat) :
    (traceField count field).eval h = .ok (count + 1 + (3 * n + field)).toUInt64 := by
  have read := eval_cell limit hc
  simp only [traceField, Scalar.eval, read, eval_num, bind, Except.bind]
  rw [show count + 1 + (3 * n + field) = count + 1 + field + n * 3 by omega]
  simp [evalBin, BinOp.isShift, w64, mask64_eq]

private theorem count_eval {n : Nat} (hc : h count = some n.toUInt64) (limit : count < 2^64) :
    (Scalar.bin .add (cell count) (num 1)).eval h = .ok (n + 1).toUInt64 := by
  have read := eval_cell limit hc
  simp only [Scalar.eval, read, eval_num, bind, Except.bind]
  simp [evalBin, BinOp.isShift, w64, mask64_eq]

private theorem write_one {addr value : Word} {j : Nat} {x : UInt64}
    (ha : addr.eval h = .ok j.toUInt64) (hv : value.eval h = .ok x)
    (small : size < 2^60) (bound : j < size) (out : Heap) (rest : List Write) :
    evalWrites size h out ((addr, value) :: rest) =
      evalWrites size h (out.put j x) rest := by
  simp [evalWrites, ha, hv, bind, Except.bind, toNat_word (show j < 2^64 by omega), bound]

private theorem data_put {xs : List UInt64} {k : Nat}
    (reads : ∀ j, j < xs.length → h (count + 1 + j) = xs[j]?)
    (hk : k < xs.length) (x : UInt64) :
    ∀ j, j < (xs.set k x).length →
      h.put (count + 1 + k) x (count + 1 + j) = (xs.set k x)[j]? := by
  intro j hj
  rw [List.length_set] at hj
  simp only [Heap.put, List.getElem?_set, Nat.add_left_cancel_iff, ite_eq_left hk, reads j hj, eq_comm]

/-- A successful event appends one triple to the incoming trace, even when
    earlier writes of the same jump have already updated memory or locals.
    Its operands and counter are read from the common incoming heap. -/
theorem record_sound {i width : Nat} {inv : Invocation} {addr value : Word} {a v : UInt64}
    (op : MemOp) (ht : TraceAt out count capacity calls events)
    (hc : h count = some events.size.toUInt64) (room : events.size < capacity)
    (fits : count + 1 + 3 * capacity ≤ size) (small : size < 2^60)
    (installed : calls[i]? = some inv) (hi : i < 2^55) (hw : 0 < width ∧ width ≤ 8)
    (ha : addr.eval h = .ok a) (hv : value.eval h = .ok v) :
    ∃ h', evalWrites size h out (record count i op width addr value) = .ok h' ∧
      TraceAt h' count capacity calls (events.push ⟨inv.tag, op, a, width, v⟩) ∧
      Unchanged out h' count (count + 1 + 3 * capacity) := by
  obtain ⟨words, padding, pref, slots, reads⟩ := ht.data
  have limit : count < 2^64 := by omega
  have header : (Scalar.lit w64 (eventHeader i op width)).eval h =
      .ok (eventHeader i op width) := by
    simp [Scalar.eval, w64, mask64_eq, pure, Except.pure]
  simp only [record, ← show eventHeader i op width =
      (i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64) from rfl]
  rw [write_one (trace_field_eval hc limit 0) header small (by omega),
    write_one (trace_field_eval hc limit 1) ha small (by omega),
    write_one (trace_field_eval hc limit 2) hv small (by omega),
    write_one (eval_num h count) (count_eval hc limit) small (by omega), evalWrites]
  refine ⟨_, rfl, ?_, ?_⟩
  · have updated := pref.stores room slots (eventHeader i op width) a v
    refine ⟨by simp [Heap.put], _, padding.drop 3, pref.push op a width v installed hi hw, ?_, ?_⟩
    · rw [← updated]
      simpa only [List.length_set] using slots
    · rw [← updated]
      rw [← slots] at reads
      have first := data_put reads (k := 3 * events.size) (by omega) (eventHeader i op width)
      have second := data_put first (k := 3 * events.size + 1) (by simp only [List.length_set]; omega) a
      have third := data_put second (k := 3 * events.size + 2) (by simp only [List.length_set]; omega) v
      intro j hj
      rw [Heap.put, ite_eq_right (by omega)]
      exact third j (by simp only [List.length_set]; omega)
  · intro j hj
    simp only [Heap.put]
    repeat
      first | rfl | omega | split

end Silmaril.Proofs.Machine.BNIL.Simulation
