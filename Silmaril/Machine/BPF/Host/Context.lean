module

public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Programs.Defs

/-! Whole-field Linux contexts in the byte-addressed Extended machine. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Host
open Programs

abbrev VM := Extended.State Unit
abbrev Code := List ISA.Extended.Concrete

def config : Extended.Config := { host := .little, aligned := true }

def features : ISA.Extended.Features :=
  { ISA.Extended.Features.disabled with helpers := true, kfuncs := true, localCalls := true }

def contextBase : Nat := 0x10000
def contextSize : Nat := 0x10000
def contextPointer : Extended.Word := .ofNat 64 contextBase

/-- Symbolic references occupy an unmapped interval below the VM stack. They
support word comparisons and differences but no access to the referent. -/
def encodeValue : Value → Option Extended.Word
  | .scalar w => some w.toBitVec
  | .ref token => if token < 2^31 then some (.ofNat 64 (2^31 + token)) else none

def layout (p : Profile) := p.hook.fields p.schema

def fieldEnd (f : Field) := f.offset + f.kind.width

/-- Reject ambiguous or misaligned layouts, including duplicate offsets. -/
def layoutOK : List Field → Bool
  | [] => true
  | f :: fs =>
      fieldEnd f ≤ contextSize && f.offset % f.kind.width == 0 &&
        fs.all (fun g => fieldEnd f ≤ g.offset || fieldEnd g ≤ f.offset) && layoutOK fs

/-- An absent field value is uninitialized. Store entries outside the layout
are private to the host. -/
def storeOK (fs : List Field) (m : Store) : Bool :=
  fs.all fun f => match m f.offset with
    | none => true
    | some v => f.kind.accepts v && (encodeValue v).isSome

def contextByte (fs : List Field) (m : Store) (i : Nat) : Extended.Cell :=
  match fs.find? (fun f => f.offset ≤ i && i < fieldEnd f) with
  | none => .unmapped
  | some f =>
      match (m f.offset).bind encodeValue with
      | none => if f.writable then .uninit else .unmapped
      | some w =>
          let b := Extended.byteAt w (i - f.offset)
          if f.writable then .rw b else .ro b

/-- Refresh only the context interval, preserving stack bytes across host calls. -/
def install (p : Profile) (m : Store) (world : Extended.World Unit) : Extended.World Unit :=
  { world with memory := world.memory.replace contextBase contextSize (contextByte (layout p) m) }

def initial (p : Profile) (m : Store) : VM :=
  Extended.initial (install p m { shared := () }) contextPointer

/-- Observe the actual destination register or the actual stored bytes. Stack
operations are silent. Every other operation must name exactly one context field. -/
def memoryEvents? (p : Profile) (m : Store) (s t : VM) (size : ISA.Size)
    (base : ISA.Reg) (off : ISA.Off) (dst : Option ISA.Reg) (signedLoad : Bool) :
    Option (List Event) := do
  let addr ← (Extended.address s.regs base off).toOption
  let width := Extended.bytes size
  if Extended.frameBase 0 ≤ addr.toNat &&
      addr.toNat + width ≤ Extended.frameBase Extended.maxFrames then return []
  guard (!signedLoad && contextBase ≤ addr.toNat && addr.toNat + width ≤ contextBase + contextSize)
  let i := addr.toNat - contextBase
  let _ ← field? (layout p) i width
  match dst with
  | some reg =>
      let v ← m i
      let expected ← encodeValue v
      guard (t.regs reg == some expected)
      return [.read i width v]
  | none =>
      let w ← (t.world.memory.load config.host config.aligned size addr).toOption
      return [.write i width (.scalar (UInt64.ofBitVec w))]

end Silmaril.Machine.BPF.Host
