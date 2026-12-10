module

public import Silmaril.X86.CPUID.Pages.Defs

public section

namespace Silmaril.Proofs.X86.CPUID.Pages

open Silmaril.X86.CPUID.Pages

theorem packUInt32LE_lowByte (b0 b1 b2 b3 : UInt8) :
    lowByte (packUInt32LE b0 b1 b2 b3) = b0 := by
  apply UInt8.toNat_inj.mp
  simp [lowByte, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte1 (b0 b1 b2 b3 : UInt8) :
    byte1 (packUInt32LE b0 b1 b2 b3) = b1 := by
  apply UInt8.toNat_inj.mp
  simp [byte1, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte2 (b0 b1 b2 b3 : UInt8) :
    byte2 (packUInt32LE b0 b1 b2 b3) = b2 := by
  apply UInt8.toNat_inj.mp
  simp [byte2, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_byte3 (b0 b1 b2 b3 : UInt8) :
    byte3 (packUInt32LE b0 b1 b2 b3) = b3 := by
  apply UInt8.toNat_inj.mp
  simp [byte3, packUInt32LE, UInt32.toNat_ofNat]
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem packUInt32LE_bytes (x : UInt32) :
    packUInt32LE (lowByte x) (byte1 x) (byte2 x) (byte3 x) = x := by
  apply UInt32.toNat_inj.mp
  simp [packUInt32LE, lowByte, byte1, byte2, byte3, UInt32.toNat_ofNat]
  have h := x.toNat_lt
  omega

end Silmaril.Proofs.X86.CPUID.Pages
