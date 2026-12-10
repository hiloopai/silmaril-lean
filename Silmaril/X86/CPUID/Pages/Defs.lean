module

public import Silmaril.X86.CPUID.Defs

/-! # Little-endian bytes of a CPUID output word -/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- Select a manual for interpretation, independently of the observed vendor bytes. -/
inductive Profile where
  | intel | amd
  deriving DecidableEq, Repr

/-- The usual little-endian slice of a word. -/
def lowByte (x : UInt32) : UInt8 := UInt8.ofNat (x.toNat % 256)
def byte1 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 256) % 256)
def byte2 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 65536) % 256)
def byte3 (x : UInt32) : UInt8 := UInt8.ofNat ((x.toNat / 16777216) % 256)

def packUInt32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

def wordBytes (x : UInt32) : List UInt8 := [lowByte x, byte1 x, byte2 x, byte3 x]

def uint64OfWords (lo hi : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| lo.toUInt64

end Silmaril.X86.CPUID.Pages
