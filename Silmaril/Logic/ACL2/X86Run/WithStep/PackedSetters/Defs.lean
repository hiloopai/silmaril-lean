module

public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters

open Standard Object

def evexByte0Name : Name := ⟨"X86ISA", "!EVEX-PREFIXES->BYTE0$INLINE"⟩
def evexByte1Name : Name := ⟨"X86ISA", "!EVEX-PREFIXES->BYTE1$INLINE"⟩
def vexByte0Name : Name := ⟨"X86ISA", "!VEX-PREFIXES->BYTE0$INLINE"⟩
def vexByte1Name : Name := ⟨"X86ISA", "!VEX-PREFIXES->BYTE1$INLINE"⟩

def evexByte0 (value packed : Object) : Object := fixedWidthUpdate 32 8 0 value packed
def evexByte1 (value packed : Object) : Object := fixedWidthUpdate 32 8 8 value packed
def vexByte0 (value packed : Object) : Object := fixedWidthUpdate 24 8 0 value packed
def vexByte1 (value packed : Object) : Object := fixedWidthUpdate 24 8 8 value packed

end Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters
