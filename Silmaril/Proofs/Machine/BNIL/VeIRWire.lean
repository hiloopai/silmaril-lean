module

public import Silmaril.Proofs.Machine.BNIL.VeIRWords

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

private theorem header_toNat (i width : Nat) (op : MemOp)
    (hi : i < 2^55) (hw : width ≤ 8) :
    ((i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)).toNat =
      i * 512 + op.code.toNat * 256 + width := by
  have hi64 : i < 2^64 := by omega
  have hw64 : width < 2^64 := by omega
  have hop : op.code.toNat ≤ 1 := by cases op <;> decide
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, veir_toNat_of_lt hi64, veir_toNat_of_lt hw64]
  have leftFits : i <<< 9 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  have opFits : op.code.toNat <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change ((i <<< 9) % 2^64) ||| (((op.code.toNat <<< 8) % 2^64) ||| width) = _
  rw [Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt opFits]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show width < 2^8 by omega)]
  have lowFits : op.code.toNat <<< 8 + width < 2^9 := by rw [Nat.shiftLeft_eq]; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt lowFits, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- The three-word trace record reconstructs the invocation tag, operation,
    width, address, and payload. The wire stores the invocation index so it
    does not have to truncate the caller-supplied tag. -/
theorem veir_decode_emitted_event (calls : List Invocation) (i width : Nat) (op : MemOp)
    (inv : Invocation) (addr value : UInt64)
    (installed : calls.toArray[i]? = some inv) (hi : i < 2^55) (hw : 0 < width ∧ width ≤ 8) :
    decodeEvent calls.toArray ((i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)) addr value =
      .ok ⟨inv.tag, op, addr, width, value⟩ := by
  let header : UInt64 := (i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)
  have packed : header.toNat = i * 512 + op.code.toNat * 256 + width := header_toNat i width op hi hw.2
  have hop : op.code.toNat ≤ 1 := by cases op <;> decide
  have callIndex : (header >>> 9).toNat = i := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, packed]
    change (i * 512 + op.code.toNat * 256 + width) / 512 = i
    omega
  have operand : (((header >>> 8) &&& 1) : UInt64).toNat = op.code.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, packed]
    change ((i * 512 + op.code.toNat * 256 + width) / 256) &&& 1 = op.code.toNat
    rw [Nat.and_one_is_mod]
    omega
  have valWidth : (header &&& 255).toNat = width := by
    rw [UInt64.toNat_and, packed]
    change (i * 512 + op.code.toNat * 256 + width) &&& (2^8 - 1) = width
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have opField : (header >>> 8) &&& 1 = op.code := UInt64.toNat_inj.mp operand
  change decodeEvent calls.toArray header addr value = _
  cases op <;> simp [decodeEvent, callIndex, installed, valWidth, opField, hw, MemOp.code,
    pure, Except.pure]

/-- Each snapshot cell is either an initialized byte or the sentinel 256. -/
@[expose] def snapshotWord : Option UInt8 → UInt64
  | none => 256
  | some byte => byte.toUInt64

private theorem decode_snapshotWord (byte : Option UInt8) : decodeByte (snapshotWord byte) = .ok byte := by
  cases byte with
  | none => rfl
  | some byte =>
    have bound := UInt8.toNat_lt byte
    have fits : byte.toUInt64 ≤ 255 := by
      rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
      change byte.toNat ≤ 255
      omega
    have nonSentinel : byte.toUInt64 ≠ 256 := by
      intro eq
      have n := congrArg UInt64.toNat eq
      rw [UInt8.toNat_toUInt64] at n
      change byte.toNat = 256 at n
      omega
    have narrow : byte.toUInt64.toUInt8 = byte := by
      apply UInt8.toNat_inj.mp
      simp
    simp [snapshotWord, decodeByte, nonSentinel, fits, narrow]

private theorem mapM_pointwise_ok {α β : Type} (xs : List α) (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons, h x List.mem_cons_self, ih (fun y mem => h y (List.mem_cons_of_mem _ mem))]
    rfl

/-- The return-wire invariant at the exit block. Unused trace cells do not
    constrain decoding. Each used header has a witness for its invocation
    index, which determines the full-width event tag. -/
structure WireMatches (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (wire : List UInt64) (trapped : Bool) (returns : Array UInt64)
    (snapshot : List (Option UInt8)) (trace : Array MemEvent) : Prop where
  length : wire.length = 1 + calls.length + layout.totalSize + 1 + 3 * capacity
  flag : wire.toArray[0]! = truth trapped
  results : wire.toArray.extract 1 (1 + calls.length) = returns
  bytes : (wire.toArray.extract (1 + calls.length) (1 + calls.length + layout.totalSize)).toList =
    snapshot.map snapshotWord
  count : wire.toArray[1 + calls.length + layout.totalSize]!.toNat = trace.size
  fits : trace.size ≤ capacity
  events : ∀ n < trace.size,
    let offset := 1 + calls.length + layout.totalSize + 1 + 3 * n
    let event := trace[n]!
    ∃ (i : Nat) (inv : Invocation), calls.toArray[i]? = some inv ∧ i < 2^55 ∧ event.tag = inv.tag ∧
      0 < event.width ∧ event.width ≤ 8 ∧
      wire.toArray[offset]! = ((i.toUInt64 <<< 9) ||| ((event.op.code <<< 8) ||| event.width.toUInt64)) ∧
      wire.toArray[offset + 1]! = event.addr ∧ wire.toArray[offset + 2]! = event.value

/-- Decode a wire satisfying the exit invariant into the corresponding source
    observations. Each trace record is decoded in order. -/
theorem veir_decodeWire_of_matches (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (wire : List UInt64) (trapped : Bool) (returns : Array UInt64)
    (snapshot : List (Option UInt8)) (trace : Array MemEvent)
    (h : WireMatches layout calls capacity wire trapped returns snapshot trace) :
    decodeWire layout calls capacity wire = .ok (trapped, returns, snapshot, trace) := by
  let offset := 1 + calls.length + layout.totalSize + 1
  let eventAt := fun n : Nat =>
    decodeEvent calls.toArray wire.toArray[offset + 3 * n]!
      wire.toArray[offset + 3 * n + 1]! wire.toArray[offset + 3 * n + 2]!
  have perEvent (n : Nat) (mem : n ∈ List.range trace.size) : eventAt n = .ok trace[n]! := by
    obtain ⟨i, inv, installed, bound, tag, pos, width, header, addr, value⟩ := h.events n (List.mem_range.mp mem)
    dsimp only [eventAt]
    rw [header, addr, value, veir_decode_emitted_event calls _ _ _ inv _ _ installed bound ⟨pos, width⟩]
    cases eventEq : trace[n]! with
    | mk _ _ _ _ _ => simp_all only
  have collected : (Array.range trace.size).mapM eventAt = .ok trace := by
    rw [Array.mapM_eq_mapM_toList, Array.toList_range, mapM_pointwise_ok _ _ (fun n => trace[n]!) perEvent]
    have ext : ((List.range trace.size).map (fun n => trace[n]!)).toArray = trace := by
      apply Array.ext (by simp)
      intro i left right
      simp [getElem!_pos trace i right]
    change Except.ok (((List.range trace.size).map (fun n => trace[n]!)).toArray) = _
    rw [ext]
  have bytes : (snapshot.map snapshotWord).mapM decodeByte = .ok snapshot := by
    rw [List.mapM_map, mapM_pointwise_ok _ (decodeByte ∘ snapshotWord) id (fun x _ => decode_snapshotWord x), List.map_id]
  have len : wire.toArray.size = offset + 3 * capacity := h.length
  have cutoff : truth trapped ≤ 1 := by cases trapped <;> decide
  have flag : (truth trapped != 0) = trapped := by cases trapped <;> decide
  have events := collected
  dsimp only [eventAt, offset] at events len
  unfold decodeWire
  dsimp only
  rw [len, h.flag, h.results, h.bytes, h.count]
  simp only [beq_self_eq_true, ite_true, cutoff, bytes, h.fits, events, flag, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Machine.BNIL.VeIRSound
