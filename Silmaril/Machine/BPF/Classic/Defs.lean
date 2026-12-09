module

public import Silmaril.Machine.BPF.Classic.VM
public import Silmaril.Machine.BPF.Classic.Verifier

@[expose] public section
namespace Silmaril.Machine.BPF.Classic

/-- Read Linux sock_filter records in host byte order. Unused fields are
ignored. Unknown opcodes and partial records fail before execution. -/
def decodeBytes (order : ISA.Endian) (bytes : List ISA.Byte) : Option Program := do
  let slots ← ISA.Wire.read bytes
  let insns ← slots.mapM fun s => ISA.Classic.decodeLoose (ISA.Classic.Raw.unpack order s)
  return insns.toArray

/-- Produce executable code only after the whole filter passes the classic checks. -/
def checkBytes (order : ISA.Endian) (bytes : List ISA.Byte) : Option Program :=
  (decodeBytes order bytes).filter verify

end Silmaril.Machine.BPF.Classic
