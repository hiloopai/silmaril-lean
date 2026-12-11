module

public import Silmaril.X86.Intrinsics.Permute.Defs
public import Silmaril.Formats.Compression.Checksum.GF2Poly
public import Silmaril.Crypto.CRC32C

/-! GFNI, PCLMULQDQ and the SSE4.2 CRC32C accumulator. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Polynomial

open Formats.Compression Datatype

def mulByte (x y : BitVec 8) : BitVec 8 :=
  .ofNat 8 (GF2Poly.mod (GF2Poly.mul x.toNat y.toNat) 0x11b)

/-- Six square-and-multiply steps give x^127. Squaring gives x^254,
including zero at x = 0. -/
def inverseByte (x : BitVec 8) : BitVec 8 :=
  let y := (List.range 6).foldl (fun a _ => mulByte (mulByte a a) x) x
  mulByte y y

/-- Output bit j uses matrix byte 7-j of the qword. -/
def affineByte (matrix : BitVec 64) (bias x : BitVec 8) : BitVec 8 :=
  maskBits fun j : Fin 8 =>
    let row := matrix.extractLsb' (8 * (7 - j.val)) 8
    (row &&& x).cpop.getLsbD 0 != bias.getLsbD j.val

def mul (w : Width) (x y : BitVec w.bits) (m : Mask := .all) (old : BitVec w.bits := x) :=
  let b := Words.ofWidth w .byte
  b.write m old fun i => mulByte (b.lanes.get x i) (b.lanes.get y i)

def affine (w : Width) (inverse : Bool) (bias : BitVec 8) (x matrices : BitVec w.bits)
    (m : Mask := .all) (old : BitVec w.bits := x) :=
  let b := Words.ofWidth w .byte
  b.write m old fun i =>
    let a := b.lanes.get x i
    let matrix := (Words.ofWidth w .qword).pick matrices (i.val / 8)
    affineByte matrix bias (if inverse then inverseByte a else a)

def clmulBlock (imm : BitVec 8) (x y : BitVec 128) : BitVec 128 :=
  let a := x.extractLsb' (if imm.getLsbD 0 then 64 else 0) 64
  let b := y.extractLsb' (if imm.getLsbD 4 then 64 else 0) 64
  .ofNat 128 (GF2Poly.mul a.toNat b.toNat)

theorem blocks (w : Width) : Packed w.bits 128 :=
  by cases w <;> exact ⟨by decide, by decide⟩

def clmul (w : Width) (imm : BitVec 8) (x y : BitVec w.bits) :=
  let p := blocks w
  p.pack fun i => clmulBlock imm (p.get x i) (p.get y i)

/-- CRC32 consumes the low byte first. The caller supplies the uncomplemented
accumulator, and zero-extends the result for a 64-bit GPR destination. -/
def crc (s : WordSize) (acc : UInt32) (x : BitVec s.bits) : UInt32 :=
  let p : Packed s.bits 8 := ⟨by decide, by cases s <;> decide⟩
  (List.ofFn (p.toBytes .little x)).foldl Crypto.crc32cUpdateByte acc

end Silmaril.X86.Intrinsics.Polynomial
