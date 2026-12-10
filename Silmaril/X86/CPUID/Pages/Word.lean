module

public import Silmaril.Prelude.Bitfield.Decl
public import Silmaril.X86.CPUID.Pages.Defs
import Silmaril.Proofs.X86.CPUID.Pages.Bytes

public section

namespace Silmaril.X86.CPUID.Pages

@[simp] theorem packUInt32LE_lowByte (b0 b1 b2 b3 : UInt8) :
    lowByte (packUInt32LE b0 b1 b2 b3) = b0 :=
  Proofs.X86.CPUID.Pages.packUInt32LE_lowByte b0 b1 b2 b3

@[simp] theorem packUInt32LE_byte1 (b0 b1 b2 b3 : UInt8) :
    byte1 (packUInt32LE b0 b1 b2 b3) = b1 :=
  Proofs.X86.CPUID.Pages.packUInt32LE_byte1 b0 b1 b2 b3

@[simp] theorem packUInt32LE_byte2 (b0 b1 b2 b3 : UInt8) :
    byte2 (packUInt32LE b0 b1 b2 b3) = b2 :=
  Proofs.X86.CPUID.Pages.packUInt32LE_byte2 b0 b1 b2 b3

@[simp] theorem packUInt32LE_byte3 (b0 b1 b2 b3 : UInt8) :
    byte3 (packUInt32LE b0 b1 b2 b3) = b3 :=
  Proofs.X86.CPUID.Pages.packUInt32LE_byte3 b0 b1 b2 b3

@[simp] theorem packUInt32LE_bytes (x : UInt32) :
    packUInt32LE (lowByte x) (byte1 x) (byte2 x) (byte3 x) = x :=
  Proofs.X86.CPUID.Pages.packUInt32LE_bytes x

end Silmaril.X86.CPUID.Pages
