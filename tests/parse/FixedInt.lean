module

import Silmaril.Parse.ByteParse.FixedInt.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Crypto.Word

open Silmaril
open Silmaril.Parse.ByteParse
open Silmaril.Parse.ByteParse.FixedInt

private theorem littleEndian_eq_leVal (wire : Bytes) :
    Wasm.Binary.littleEndian wire = KBytes.leVal wire := by
  induction wire with
  | nil => rfl
  | cons b tail ih => simp [Wasm.Binary.littleEndian, KBytes.leVal, ih]

-- The byte-array cursor and a well-formed packed rope read the same LE field.
example (rope : KBytes) (hwf : rope.wf = true) (off width : Nat)
    (hfit : off + width ≤ rope.len) :
    (unsigned .little width).parse ⟨rope.toList.toArray⟩ rope.len off =
      .ok (BitVec.ofNat (8 * width) (rope.read off width)) (off + width) := by
  let source : ByteArray := ⟨rope.toList.toArray⟩
  let wire := seg source off (off + width)
  have hsize : source.size = rope.len := (size_ofList rope.toList).trans (rope.length_toList hwf)
  have hlen : wire.length = width := by
    change (seg source off (off + width)).length = width
    rw [length_seg, hsize]
    omega
  have hvalue : rope.read off width = Wasm.Binary.littleEndian wire := by
    rw [rope.read_eq off width hwf hfit, littleEndian_eq_leVal]
    simp [wire, source]
  have h : (unsigned .little width).G wire (BitVec.ofNat (8 * width) (rope.read off width)) :=
    ⟨rope.read off width, ⟨hlen, hvalue⟩, rfl⟩
  have hrun := (unsigned .little width).complete (bs := source) (st := rope.len) (i := off)
    h (by simpa only [hlen] using hfit) (by rw [hsize]) (by rw [hlen])
  simpa only [hlen] using hrun

-- 16 bits. The 0x80 octet is significant in different positions.
example : runAll (unsigned .little 2).parse ⟨#[0x01, 0x80]⟩ = .ok 0x8001 := rfl
example : runAll (unsigned .big 2).parse ⟨#[0x80, 0x01]⟩ = .ok 0x8001 := rfl
example : runAll (signed .little 2).parse ⟨#[0x01, 0x80]⟩ = .ok (-32767) := rfl
example : runAll (signed .big 2).parse ⟨#[0x01, 0x80]⟩ = .ok 384 := rfl

-- 32 bits. Compare the unsigned carrier with the existing Word conversions.
example : runAll (unsigned .little 4).parse ⟨#[0x78, 0x56, 0x34, 0x12]⟩ =
    .ok (Crypto.ofBytesLE32 0x78 0x56 0x34 0x12).toBitVec := rfl
example : runAll (unsigned .big 4).parse ⟨#[0x12, 0x34, 0x56, 0x78]⟩ =
    .ok (Crypto.ofBytesBE32 0x12 0x34 0x56 0x78).toBitVec := rfl
example : runAll (signed .little 4).parse ⟨#[0x00, 0x00, 0x00, 0x80]⟩ =
    .ok (-2147483648) := rfl
example : runAll (signed .big 4).parse ⟨#[0x80, 0x00, 0x00, 0x00]⟩ =
    .ok (-2147483648) := rfl

-- 64 bits. The signed checks use the positive and negative extrema.
example : runAll (unsigned .little 8).parse ⟨#[8, 7, 6, 5, 4, 3, 2, 1]⟩ =
    .ok (Crypto.ofBytesLE64 8 7 6 5 4 3 2 1).toBitVec := rfl
example : runAll (unsigned .big 8).parse ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩ =
    .ok (Crypto.ofBytesBE64 1 2 3 4 5 6 7 8).toBitVec := rfl
example : runAll (signed .little 8).parse ⟨#[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]⟩ =
    .ok 9223372036854775807 := rfl
example : runAll (signed .big 8).parse ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0]⟩ =
    .ok (-9223372036854775808) := rfl

-- Prefix parsing can start at an offset and leave bytes available to the next parser.
example : (signed .big 2).parse ⟨#[0, 0xff, 0xfe, 0xaa]⟩ 4 1 = .ok (-2) 3 := rfl
example : (unsigned .little 2).parse ⟨#[1, 2, 3]⟩ 3 0 = .ok 0x0201 2 := rfl
example : runAll (unsigned .little 2).parse ⟨#[1, 2, 3]⟩ = .error ⟨2, .trailing⟩ := rfl
example : runAll (signed .big 4).parse ⟨#[1, 2, 3]⟩ = .error ⟨3, .eof⟩ := rfl
example : (unsigned .big 4).parse ⟨#[0, 1, 2, 3, 4]⟩ 4 1 = .err ⟨4, .eof⟩ := rfl
example : runAll (signed .little 0).parse ⟨#[]⟩ = .ok 0 := rfl

-- The public laws compose for both signed and unsigned encode/parse round trips.
example (order : Endian) (word : BitVec 64) (rest : Bytes) :
    (unsigned order 8).parse ⟨(encode order (width := 8) word ++ rest).toArray⟩
      (encode order (width := 8) word ++ rest).length 0 = .ok word 8 :=
  unsigned_prefix (encode_unsigned order (width := 8) word) rest

example (order : Endian) (value : Int) (hmin : -32768 ≤ value) (hmax : value < 32768) :
    runAll (signed order 2).parse ⟨(encode order (width := 2) (BitVec.ofInt 16 value)).toArray⟩ =
      .ok value := by
  simpa using signed_exact (encode_signed order (width := 2) (by decide) hmin hmax) []
