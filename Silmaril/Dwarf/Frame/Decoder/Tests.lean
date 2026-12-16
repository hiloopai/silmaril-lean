module

import Silmaril.Dwarf.Frame.Thms
meta import Silmaril.Dwarf.Frame.Defs

/-! # Synthetic sections and malformed variants. No object files needed. -/

namespace Silmaril.Dwarf.Frame.DecoderTests

-- Executable regressions on byte arrays. These guards introduce no proof terms.
local instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error f => e == f
    | _, _ => false

/-- DWARF32, 8-byte addresses. Negative data alignment and implicit operands. -/
def cie : List UInt8 :=
  [20, 0, 0, 0, 255, 255, 255, 255, 4, 0, 8, 0, 2, 0x78, 16,
   0x0c, 7, 8, 0x90, 1, 0x08, 6, 0, 0]

def fde (ptr : UInt8) : List UInt8 :=
  [28, 0, 0, 0, ptr, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
   0x41, 0x0e, 16, 0x86, 2, 0, 0, 0]

def machine : Machine where
  width := .w64
  reg := fun r => if r = 7 then some 984 else none
  load := fun a => if a = 992 then some 42 else if a = 984 then some 2000 else none

def check (bs : List UInt8) (pc : Nat := 102) :=
  (decodeFrame .little ⟨bs.toArray⟩).map fun s =>
    s.validateAt pc machine ⟨1000, 42, [(6, 2000)]⟩

#guard check (cie ++ fde 0) == .ok (.ok ())
#guard check (fde 32 ++ cie) == .ok (.ok ())
#guard check (cie ++ fde 0) 101 ==
    .ok (.error (.recovery (.cfaMismatch 1000 992)))
#guard check (cie ++ fde 0 ++ fde 0) == .ok (.error .ambiguous)
#guard check [] == .ok (.error .uncovered)
#guard check (cie ++ fde 1) == .error (.badCiePointer 24 1)
#guard check (fde 0) == .error (.badCiePointer 0 0)

#guard check (cie.set 8 5) == .error (.unsupportedVersion 0 5)
#guard check (cie.set 9 122) == .error (.unsupportedAugmentation 0)
#guard check (cie.set 10 2) == .error (.unsupportedAddressSize 0 2)
#guard check (cie.set 11 1) == .error (.unsupportedSegment 0)
#guard check (cie.set 23 0x41) == .error (.unsupportedInitialInstruction 0)
#guard check ((cie.set 0 19).take 23) == .error (.misaligned 0)
#guard check (cie ++ (fde 0).set 31 0x2e) == .error (.unsupportedOpcode 55 0x2e)
#guard check (cie ++ (fde 0).set 31 0x0b) == .error (.program 24 .stackUnderflow)
#guard check (cie.set 23 0x80 ++ fde 0) == .error (.wire 24 .truncated)
#guard check (cie.set 0 21) == .error (.wire 0 .truncated)
#guard check [0xf0, 255, 255, 255] == .error (.wire 0 .reservedLength)

/-- DWARF64 lengths and identifiers with independent 4-byte addresses. -/
def big : List UInt8 :=
  [255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 20,
   255, 255, 255, 255, 255, 255, 255, 255,
   4, 0, 4, 0, 1, 0x7c, 14, 0x0c, 13, 0, 0x08, 14,
   255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 16,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 16]

#guard ((decodeFrame .big ⟨big.toArray⟩).map fun s =>
    validateAt s.table 258 ⟨.w32, fun r => some r, fun _ => none⟩ ⟨13, 14, []⟩)
    == .ok (.ok ())

def instructions (bs : List UInt8) :=
  Decode.stream (Decode.instruction .little .w32 (-4)) (.ofBytes ⟨bs.toArray⟩)

-- Independent expectations for the entire compact operand space and the
-- reserved and user-defined extended opcodes.
#guard (List.range 64).all fun n =>
  instructions [UInt8.ofNat (64 + n), UInt8.ofNat (128 + n), 3, UInt8.ofNat (192 + n)] ==
    .ok [.advance n, .edit (.column n (.offset (-12))), .restore n]
#guard (List.range (0x40 - 0x17)).all fun i =>
  let code := 0x17 + i
  instructions [UInt8.ofNat code] == .error (.unsupportedOpcode 0 code)

#guard instructions [0x01, 9, 0, 0, 0, 0x02, 17, 0x03, 0, 1, 0x04, 0, 0, 1, 0] ==
    .ok [.setLoc 9, .advance 17, .advance 256, .advance 65536]

#guard instructions [0x05, 70, 2, 0x06, 70, 0xc2, 0x07, 2, 0x09, 1, 2, 0x0a, 0x0b] ==
    .ok [.edit (.column 70 (.offset (-8))), .restore 70, .restore 2,
      .edit (.column 2 .undefined), .edit (.column 1 (.register 2)),
      .rememberState, .restoreState]

#guard instructions [0x0d, 6, 0x11, 80, 0x7e, 0x12, 5, 0x7c, 0x13, 3,
      0x14, 2, 1, 0x15, 3, 0x7f] ==
    .ok [.edit (.cfaRegister 6), .edit (.column 80 (.offset 8)), .edit (.cfa (.base 5 16)),
      .edit (.cfaOffset (-12)), .edit (.column 2 (.valOffset (-4))),
      .edit (.column 3 (.valOffset 4))]

#guard instructions [0x0f, 1, 0x30, 0x10, 5, 2, 0x23, 4, 0x16, 7, 1, 0x31] ==
    .ok [.edit (.cfa (.expression [0x30])), .edit (.column 5 (.expression [0x23, 4])),
      .edit (.column 7 (.valExpression [0x31]))]
#guard instructions [0x0f, 3, 0x30] == .error (.wire 2 .truncated)

-- Invalid expressions fail in unused CIEs, overwritten rules and unrequested
-- columns. The outer position is the CFI opcode, the inner one is block-relative.
#guard check (cie.take 15 ++ [0x0f, 2, 0x30, 0x9c, 0x0c, 7, 8, 0, 0]) ==
    .error (.expression 15 (.forbiddenOp 1 0x9c))
#guard check (cie ++ (fde 0).take 24 ++ [0x10, 63, 1, 0x97, 0x07, 63, 0, 0]) ==
    .error (.expression 48 (.forbiddenOp 0 0x97))
#guard check (cie ++ (fde 0).take 24 ++ [0x16, 63, 1, 0xa1, 0, 0, 0, 0]) ==
    .error (.expression 48 (.forbiddenOp 0 0xa1))
#guard instructions [0x0f, 1, 0x10, 0x0a] ==
    .error (.expression 0 (.wire 1 .truncated))
#guard instructions [0x0f, 2, 0x08, 0x9c, 0x0a] ==
    .ok [.edit (.cfa (.expression [0x08, 0x9c])), .rememberState]

/-- No embedded width. The return column 130 fits in an unsigned byte, but
needs two ULEB bytes. Exercise both legacy headers and strict rejection. -/
def old (v : UInt8) (ret : List UInt8) : List UInt8 :=
  [12, 0, 0, 0, 255, 255, 255, 255, v, 0, 1, 0x78] ++ ret

def metadata (bs : List UInt8) (w : Width) :=
  (decodeFrame .little ⟨bs.toArray⟩ (some w)).map fun s =>
    s.cies.map fun p => (p.2.width, p.2.returnReg)

#guard check (old 1 [130, 0, 0, 0]) == .error (.unsupportedVersion 0 1)
#guard check (old 3 [130, 1, 0, 0]) == .error (.unsupportedVersion 0 3)
#guard metadata (old 1 [130, 0, 0, 0]) .w32 == .ok [(.w32, 130)]
#guard metadata (old 3 [130, 1, 0, 0]) .w64 == .ok [(.w64, 130)]
#guard metadata (old 2 [130, 1, 0, 0]) .w64 == .error (.unsupportedVersion 0 2)
#guard metadata cie .w32 == .ok [(.w64, 16)]

-- Version 4 ignores a supplied 32-bit legacy width. The three LEB fields
-- span two bytes each. The first edit must begin exactly after the last one.
def wideFields : List UInt8 :=
  cie.take 12 ++ [0x82, 1, 0xff, 0x7e, 0x80, 1, 0x81, 2, 0, 0, 0, 0]

#guard ((decodeFrame .little ⟨wideFields.toArray⟩ (some .w32)).map (·.cies)) ==
  .ok [(0, ⟨.w64, 130, -129, 128, [.column 1 (.offset (-258)), .nop, .nop, .nop, .nop]⟩)]
#guard check (cie.set 12 0) == .error (.program 0 .zeroAlignment)
#guard metadata ((old 3 [0x80, 0x80, 0x80, 0x80]) ++ cie) .w64 ==
  .error (.wire 12 .truncated)

/-- Derive a reader result from independent byte premises. No executable
opcode table or reduction of the input array is needed. -/
theorem signed_offset (e : Wire.Endian) (w : Width) (a b c d : Wire.Cursor)
    (byte : Wire.Field e 1 a 0x11 b) (reg : Encoding.Unsigned b 80 c)
    (displacement : Encoding.Signed c (-2) d) :
    Decode.instruction e w (-4) a = .ok (.edit (.column 80 (.offset 8)), d) :=
  (Encoding.instruction_iff ..).mpr
    ⟨⟨.offsetExtendedSf, b, byte, 80, c, -2, reg, displacement, rfl⟩,
      by simp [Expression.Allowed, Expression.operand]⟩

end Silmaril.Dwarf.Frame.DecoderTests
