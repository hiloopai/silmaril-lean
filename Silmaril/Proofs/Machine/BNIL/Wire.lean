module

public import Silmaril.Proofs.Machine.BNIL.VeIRSound

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL
open VeIRCore VeIRSound

/-- The wire stores an invocation index instead of truncating its tag. -/
def eventHeader (i : Nat) (op : MemOp) (width : Nat) : UInt64 :=
  (i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)

/-- The occupied prefix of the trace allocation. The witness at each position
identifies the original invocation, even when multiple calls share a tag. -/
structure TracePrefix (calls : List Invocation) (events : Array MemEvent)
    (words : List UInt64) : Prop where
  length : words.length = 3 * events.size
  record : ∀ (n : Nat) (e : MemEvent), events[n]? = some e →
    ∃ (i : Nat) (inv : Invocation), calls[i]? = some inv ∧ i < 2^55 ∧ e.tag = inv.tag ∧
      0 < e.width ∧ e.width ≤ 8 ∧
      words[3 * n]? = some (eventHeader i e.op e.width) ∧
      words[3 * n + 1]? = some e.addr ∧ words[3 * n + 2]? = some e.value

theorem TracePrefix.empty (calls : List Invocation) : TracePrefix calls #[] [] :=
  ⟨rfl, by simp⟩

variable {calls : List Invocation} {events : Array MemEvent} {words : List UInt64}

theorem TracePrefix.push (h : TracePrefix calls events words)
    {i : Nat} {inv : Invocation} (op : MemOp) (addr : UInt64) (width : Nat) (value : UInt64)
    (installed : calls[i]? = some inv) (hi : i < 2^55) (hw : 0 < width ∧ width ≤ 8) :
    TracePrefix calls (events.push ⟨inv.tag, op, addr, width, value⟩)
      (words ++ [eventHeader i op width, addr, value]) := by
  have len := h.length
  constructor
  · simp [len, Nat.mul_add]
  intro n e hn
  rw [Array.getElem?_push] at hn
  split at hn
  · rename_i eq
    subst n
    cases hn
    refine ⟨i, inv, installed, hi, rfl, hw.1, hw.2, ?_, ?_, ?_⟩ <;>
      rw [List.getElem?_append_right (by omega), len] <;> simp
  · obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp hn
    obtain ⟨j, call, mem, bound, tag, positive, widthBound, header, address, payload⟩ :=
      h.record n e hn
    refine ⟨j, call, mem, bound, tag, positive, widthBound, ?_, ?_, ?_⟩ <;>
      rw [List.getElem?_append_left (by omega)] <;> assumption

/-- Three stores immediately after the used prefix leave all later words
untouched, even when the unused part is nonzero. -/
theorem TracePrefix.stores (h : TracePrefix calls events words)
    {capacity : Nat} {padding : List UInt64} (room : events.size < capacity)
    (slots : (words ++ padding).length = 3 * capacity)
    (header addr value : UInt64) :
    let j := 3 * events.size
    (((words ++ padding).set j header).set (j + 1) addr).set (j + 2) value =
      (words ++ [header, addr, value]) ++ padding.drop 3 := by
  rw [List.length_append, h.length] at slots
  have enough : 3 ≤ padding.length := by omega
  dsimp only
  rw [← h.length, List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega), List.append_assoc]
  match padding with
  | [] | [_] | [_, _] => simp at enough
  | _ :: _ :: _ :: _ => simp

/-- Concatenate the five parts of the all-i64 result in their ABI order. -/
def packWire (trapped : Bool) (returns : Array UInt64) (snapshot : List (Option UInt8))
    (count : Nat) (traceWords : List UInt64) : List UInt64 :=
  [truth trapped] ++ returns.toList ++ snapshot.map snapshotWord ++ [count.toUInt64] ++ traceWords

private theorem extract_field (before field after : List UInt64) {start stop : Nat}
    (hstart : start = before.length) (hstop : stop = start + field.length) :
    ((before ++ field ++ after).toArray.extract start stop).toList = field := by
  rw [Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop, hstop,
    Nat.add_sub_cancel_left, hstart, List.append_assoc, List.drop_left, List.take_left]

private theorem read_field {before field after : List UInt64} {i index : Nat} {value : UInt64}
    (position : index = before.length + i) (read : field[i]? = some value) :
    (before ++ (field ++ after)).toArray[index]! = value := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
  rw [getElem!_def, List.getElem?_toArray, position, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left bound, read]

/-- The decoder observes every used trace entry and ignores the remaining
allocation. This also covers a trapped exit with a partial trace. -/
theorem TracePrefix.decode (h : TracePrefix calls events words)
    (trapped : Bool) (returns : Array UInt64) (snapshot : List (Option UInt8))
    (padding : List UInt64) {layout : MemoryLayout} {capacity : Nat}
    (resultCount : returns.size = calls.length) (byteCount : snapshot.length = layout.totalSize)
    (bound : capacity < 2^64) (slots : (words ++ padding).length = 3 * capacity) :
    decodeWire layout calls capacity (packWire trapped returns snapshot events.size (words ++ padding)) =
      .ok (trapped, returns, snapshot, events) := by
  have fits : events.size ≤ capacity := by
    rw [List.length_append, h.length] at slots
    omega
  apply veir_decodeWire_of_matches
  unfold packWire
  constructor
  · rw [List.length_append, slots]
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
      List.length_map, resultCount, byteCount]
  · simp only [List.append_assoc, List.cons_append, List.nil_append, List.getElem!_toArray]
    rfl
  · apply Array.toList_inj.mp
    rw [List.append_assoc _ _ (words ++ padding), List.append_assoc]
    apply extract_field _ _ _ rfl
    simp [resultCount]
  · rw [List.append_assoc _ _ (words ++ padding)]
    apply extract_field _ _ _
    · simp [resultCount, Nat.add_comm]
    · simp [byteCount]
  · rw [List.append_assoc _ _ (words ++ padding),
      read_field (i := 0) (value := events.size.toUInt64) (by simp [resultCount, byteCount] <;> omega) rfl]
    change (UInt64.ofNat events.size).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · exact fits
  · intro n hn
    dsimp only
    rw [getElem!_pos events n hn]
    obtain ⟨i, inv, mem, hi, tag, positive, widthBound, header, addr, payload⟩ :=
      h.record n events[n] (Array.getElem?_eq_getElem hn)
    refine ⟨i, inv, by simpa using mem, hi, tag, positive, widthBound, ?_, ?_, ?_⟩
    · exact read_field (by simp [resultCount, byteCount] <;> omega) header
    · exact read_field (by simp [resultCount, byteCount] <;> omega) addr
    · exact read_field (by simp [resultCount, byteCount] <;> omega) payload

end Silmaril.Proofs.Machine.BNIL.Simulation
