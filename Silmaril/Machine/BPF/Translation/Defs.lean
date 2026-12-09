module

public import Silmaril.Machine.BPF.Translation.Profile

/-! Checked entry points. The caller chooses independent input and output
byte orders. Decoding the source is strict, including reserved fields. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Translation

variable {H K : Type}

def accepts (p : List ISA.Classic.Insn) : Bool :=
  Classic.verify p.toArray && p.all supported

/-- Use `H = K = Empty` for the no-external fragment. No identifier or
external environment is needed to embed the output into another instance. -/
def compile (p : List ISA.Classic.Insn) : Option (List (ISA.Extended.Insn H K)) :=
  if accepts p then some (emit p) else none

def usesPacket : ISA.Classic.Insn → Bool
  | .loadAbs .. | .loadInd .. | .loadMsh .. => true
  | _ => false

/-- Switch off every optional instruction family except legacy packet
access, and that too when the source contains no such instruction. -/
def features (p : List ISA.Classic.Insn) : ISA.Extended.Features :=
  { ISA.Extended.Features.disabled with packet := p.any usesPacket }

def compileRaw (rs : List ISA.Classic.Raw) : Option (List ISA.Extended.Raw) := do
  let p ← rs.mapM ISA.Classic.decode
  let q ← compile p
  return ISA.Extended.encodeProgram q

def compileBytes (src dst : ISA.Endian) (bs : List ISA.Byte) : Option (List ISA.Byte) := do
  let p ← ISA.Classic.fromBytes src bs
  let q ← compile p
  return ISA.Extended.toBytes dst q

end Silmaril.Machine.BPF.Translation
