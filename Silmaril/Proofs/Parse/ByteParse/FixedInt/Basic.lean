module

public import Silmaril.Parse.ByteParse.FixedInt.Defs
public import Silmaril.Parse.ByteParse.Thms

@[expose] public section

namespace Silmaril.Proofs.Parse.ByteParse.FixedInt

open Silmaril.Parse.ByteParse
open Silmaril.Parse.ByteParse.FixedInt

variable {order : Endian} {width : Nat}

theorem unsignedLawful (order : Endian) (width : Nat) : (unsigned order width).Lawful := by
  cases order <;> unfold unsigned <;> infer_instance

attribute [local instance] unsignedLawful

theorem signedLawful (order : Endian) (width : Nat) : (signed order width).Lawful := by
  unfold signed
  infer_instance

attribute [local instance] signedLawful

private theorem bigEndian_reverse (wire : Bytes) :
    Spec.bigEndian wire.reverse = Silmaril.Wasm.Binary.littleEndian wire := by
  induction wire with
  | nil => rfl
  | cons byte tail ih =>
    have step : Spec.bigEndian (tail.reverse ++ [byte]) =
        Spec.bigEndian tail.reverse * 256 + byte.toNat := by
      simp [Spec.bigEndian, List.foldl_append]
    rw [List.reverse_cons, step, ih, Silmaril.Wasm.Binary.littleEndian]
    omega

theorem encode_unsigned (order : Endian) {width : Nat} (word : BitVec (8 * width)) :
    (unsigned order width).G (encode order word) word := by
  obtain ⟨hlen, hvalue⟩ := Enc.le_G width word.toNat word.isLt
  refine ⟨word.toNat, ?_, by simp [BitVec.ofNat_toNat]⟩
  cases order with
  | little => exact ⟨hlen, hvalue⟩
  | big => exact ⟨by simpa [encode] using hlen, by simpa [encode, bigEndian_reverse] using hvalue⟩

theorem encode_signed (order : Endian) {width : Nat} (hwidth : 0 < width) {value : Int}
    (hmin : -2 ^ (8 * width - 1) ≤ value) (hmax : value < 2 ^ (8 * width - 1)) :
    (signed order width).G (encode order (BitVec.ofInt (8 * width) value)) value :=
  ⟨_, encode_unsigned order _, BitVec.toInt_ofInt_eq_self (by omega) hmin hmax⟩

private theorem unsigned_length {wire : Bytes} {word : BitVec (8 * width)}
    (h : (unsigned order width).G wire word) : wire.length = width := by
  obtain ⟨_, h, _⟩ := h
  cases order <;> exact h.1

private theorem signed_length {wire : Bytes} {value : Int} (h : (signed order width).G wire value) :
    wire.length = width := by
  obtain ⟨_, hw, _⟩ := h
  exact unsigned_length hw

theorem unsigned_prefix {wire : Bytes} {word : BitVec (8 * width)}
    (h : (unsigned order width).G wire word) (rest : Bytes) :
    (unsigned order width).parse ⟨(wire ++ rest).toArray⟩ (wire ++ rest).length 0 = .ok word width := by
  simpa only [unsigned_length h] using (unsigned order width).complete.run_append h rest

theorem signed_prefix {wire : Bytes} {value : Int} (h : (signed order width).G wire value)
    (rest : Bytes) :
    (signed order width).parse ⟨(wire ++ rest).toArray⟩ (wire ++ rest).length 0 = .ok value width := by
  simpa only [signed_length h] using (signed order width).complete.run_append h rest

private theorem runAll_append {α : Type} (parse : Parser α) (wire rest : Bytes) {value : α}
    {next : Nat} (hlen : wire.length = next)
    (h : parse ⟨(wire ++ rest).toArray⟩ (wire ++ rest).length 0 = .ok value next) :
    runAll parse ⟨(wire ++ rest).toArray⟩ =
      if rest.isEmpty then .ok value else .error ⟨next, .trailing⟩ := by
  rw [runAll, size_ofList, h, ← hlen]
  cases rest <;> simp

theorem unsigned_exact {wire : Bytes} {word : BitVec (8 * width)}
    (h : (unsigned order width).G wire word) (rest : Bytes) :
    runAll (unsigned order width).parse ⟨(wire ++ rest).toArray⟩ =
      if rest.isEmpty then .ok word else .error ⟨width, .trailing⟩ :=
  runAll_append (unsigned order width).parse wire rest (unsigned_length h) (unsigned_prefix h rest)

theorem signed_exact {wire : Bytes} {value : Int} (h : (signed order width).G wire value)
    (rest : Bytes) :
    runAll (signed order width).parse ⟨(wire ++ rest).toArray⟩ =
      if rest.isEmpty then .ok value else .error ⟨width, .trailing⟩ :=
  runAll_append (signed order width).parse wire rest (signed_length h) (signed_prefix h rest)

private theorem leAux_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width)
    (shift acc : Nat) : leAux width shift acc bs stop pos = .err ⟨stop, .eof⟩ := by
  induction width generalizing pos shift acc with
  | zero => omega
  | succ width ih =>
    by_cases h : pos < stop
    · simp only [leAux, h, show pos < bs.size by omega, ↓reduceDIte]
      exact ih (by omega) (by omega) _ _
    · have : pos = stop := by omega
      simp [leAux, this]

private theorem beAux_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width)
    (acc : Nat) : beAux width acc bs stop pos = .err ⟨stop, .eof⟩ := by
  induction width generalizing pos acc with
  | zero => omega
  | succ width ih =>
    by_cases h : pos < stop
    · simp only [beAux, h, show pos < bs.size by omega, ↓reduceDIte]
      exact ih (by omega) (by omega) _
    · have : pos = stop := by omega
      simp [beAux, this]

theorem unsigned_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width) :
    (unsigned order width).parse bs stop pos = .err ⟨stop, .eof⟩ := by
  cases order with
  | little =>
    simp [unsigned, Grammar.map, Grammar.le, le, Parser.map, leAux_short hpos hstop hshort]
  | big =>
    simp [unsigned, Grammar.map, Grammar.be, be, Parser.map, beAux_short hpos hstop hshort]

theorem signed_short {bs : ByteArray} {stop pos : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ bs.size) (hshort : stop < pos + width) :
    (signed order width).parse bs stop pos = .err ⟨stop, .eof⟩ := by
  simp [signed, Grammar.map, Parser.map, unsigned_short (order := order) hpos hstop hshort]

theorem signed_of_unsigned {bs : ByteArray} {stop pos next : Nat} {word : BitVec (8 * width)}
    (h : (unsigned order width).parse bs stop pos = .ok word next) :
    (signed order width).parse bs stop pos = .ok
      (if word.msb then (word.toNat : Int) - (2 ^ (8 * width) : Nat) else word.toNat) next := by
  simp [signed, Grammar.map, Parser.map, h, BitVec.toInt_eq_msb_cond]

end Silmaril.Proofs.Parse.ByteParse.FixedInt
