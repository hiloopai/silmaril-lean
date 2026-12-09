module

public import Silmaril.Machine.BPF.ISA.Classic
public import Silmaril.Machine.BPF.ISA.Decode

/-! Whole-stream codecs. An empty byte string denotes an empty list. Program
execution, control-flow checks and platform acceptance are separate concerns. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA

namespace Classic

def toBytes (e : Endian) (is : List Insn) : List Byte :=
  Wire.write (is.map fun i => (encode i).pack e)

def fromBytes (e : Endian) (bs : List Byte) : Option (List Insn) := do
  let ss ← Wire.read bs
  ss.mapM fun s => decode (Raw.unpack e s)

end Classic

namespace Extended

def encodeProgram (is : List Concrete) : List Raw := is.flatMap encode

/-- Slot 0x18 consumes exactly one continuation. Never decode it as a separate
instruction or resynchronize after an invalid opcode. -/
def decodeProgram (p : Profile) (f : Features) : List Raw → Option (List Concrete)
  | [] => some []
  | r :: rs =>
    if r.code = 0x18 then
      match rs with
      | [] => none
      | s :: rest => do
        let i ← decode p f [r, s]
        return i :: (← decodeProgram p f rest)
    else do
      let i ← decode p f [r]
      return i :: (← decodeProgram p f rs)

def toBytes (e : Endian) (is : List Concrete) : List Byte :=
  Wire.write ((encodeProgram is).map (Raw.pack e))

def fromBytes (e : Endian) (p : Profile) (f : Features) (bs : List Byte) :
    Option (List Concrete) := do
  let ss ← Wire.read bs
  decodeProgram p f (ss.map (Raw.unpack e))

end Extended
end Silmaril.Machine.BPF.ISA
