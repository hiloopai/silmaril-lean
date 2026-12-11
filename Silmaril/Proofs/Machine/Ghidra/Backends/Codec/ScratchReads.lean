module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs

namespace Silmaril.Machine.Ghidra.Backends.Codec.Proofs

open Varint.Codec

private def flags (r : Regs) (a b c : Nat) : Regs :=
  { r with
    cf := 0
    of_ := 0
    sf := Binary.INT_SLESS.eval 1 a 0
    zf := Binary.INT_EQUAL.eval 1 b 0
    pf := Binary.INT_EQUAL.eval 1 (Unary.POPCOUNT.eval 1 1 (c &&& 255) &&& 1) 0 }

-- Keep the three flag operands distinct until we establish what each load returns.
private theorem step59 (l : Layout) (r : Regs) (s : State) :
    let addr := (0xfffffffffffffff6 + r.rsp) % modulus 8
    (Instr.mk 59 5 ops59).step l r s = (do
      let (v, s) ← load l s addr
      let s ← store l s addr 1 (v &&& 127)
      let (a, s) ← load l s addr
      let (b, s) ← load l s addr
      let (c, s) ← load l s addr
      return .next 64 (flags r a b c) s) := by
  rfl

private theorem scratch_region {l : Layout} (valid : l.valid = true) (s : State) (kind : Kind) :
    region l s kind l.scratch 1 =
      if s.base ≤ l.scratch ∧ l.scratch + 1 ≤ s.base + s.bytes.size then
        .ok .scratch
      else .error (.bounds kind l.scratch 1) := by
  simp only [Layout.valid, disjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at valid
  have notBuffer : ¬ (l.buffer ≤ l.scratch ∧ l.scratch + 1 ≤ l.buffer + 9) := by omega
  have notResult : ¬ (l.result ≤ l.scratch ∧ l.scratch + 1 ≤ l.result + 8) := by omega
  have top : l.scratch + 1 ≤ l.rsp := by unfold Layout.scratch; omega
  simp only [region, Bool.and_eq_true, decide_eq_true_eq, notBuffer, notResult, top,
    Nat.le_refl, and_self, ↓reduceIte]
  rfl

private theorem events_append (es : Array Event) (a b c : Event) :
    ((((es.push a).push b).push c).push c).push c = es ++ #[a, b, c, c, c] := by
  simp only [Array.push_eq_append, Array.append_assoc]
  rfl

public theorem scratch_reads {l : Layout} {r : Regs} {s : State} {out : Flow}
    (valid : l.valid = true) (stack : r.rsp = l.rsp)
    (h : (Instr.mk 59 5 ops59).step l r s = .ok out) :
    ∃ (byte : UInt8) (r' : Regs),
      s.bytes[l.scratch - s.base]?.join = some byte ∧
      let masked := byte.toNat &&& 127
      let reread := Event.mk .load .scratch l.scratch 1 masked
      out = .next 64 r' { s with
        bytes := s.bytes.setIfInBounds (l.scratch - s.base) (some masked.toUInt8)
        events := s.events ++ #[Event.mk .load .scratch l.scratch 1 byte.toNat,
          Event.mk .store .scratch l.scratch 1 masked, reread, reread, reread] } := by
  have addr : (0xfffffffffffffff6 + r.rsp) % modulus 8 = l.scratch := by
    simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    unfold modulus Layout.scratch
    omega
  rw [step59, addr] at h
  by_cases bounds : s.base ≤ l.scratch ∧ l.scratch + 1 ≤ s.base + s.bytes.size
  · cases get : s.bytes[l.scratch - s.base]?.join with
    | none =>
      simp only [load, bind, Except.bind, scratch_region valid, ite_eq_left bounds, get] at h
      contradiction
    | some byte =>
      have inside : l.scratch - s.base < s.bytes.size := by omega
      have small : byte.toNat &&& 127 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      simp [load, store, bind, Except.bind, pure, Except.pure, scratch_region valid,
        bounds, get, Array.getElem?_setIfInBounds_self_of_lt inside, Nat.mod_eq_of_lt small] at h
      let masked := byte.toNat &&& 127
      refine ⟨byte, flags r masked masked masked, rfl, ?_⟩
      simpa [masked, events_append] using h.symm
  · simp only [load, bind, Except.bind, scratch_region valid, ite_eq_right bounds] at h
    contradiction

end Silmaril.Machine.Ghidra.Backends.Codec.Proofs
