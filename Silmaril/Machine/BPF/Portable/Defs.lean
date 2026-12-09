module

public import Silmaril.Machine.BPF.Core.Layouts
public import Silmaril.Machine.BPF.Extended.Defs

/-! # Portability of an unsigned field read across two BTF layouts

The relocation boundary consumes and produces section bytes. The execution
boundary decodes the entire stream and uses the Extended VM's ordinary entry
state, including its reserved stack. See `docs/projects/bpf/Portable.md`.
-/

@[expose] public section
namespace Silmaril.Machine.BPF.Portable

/-- Apply decoded .BTF.ext relocations to one wire section. -/
def relocateBytes (src dst : BTF.Graph) (p : Core.Profile) (ext : BTF.Ext)
    (name : BTF.Bytes) (input : List ISA.Byte) : Core.Result (List ISA.Byte) := do
  let slots ← Core.requireSome .badInsn (ISA.Wire.read input)
  let code := slots.map (ISA.Extended.Raw.unpack p.endian)
  let out ← Core.relocateSection src dst p ext name code
  return ISA.Wire.write (out.code.map (ISA.Extended.Raw.pack p.endian))

def readExit (size : ISA.Size) (off : ISA.Off) : List ISA.Extended.Concrete :=
  [.core (.load size 0 1 off), .core .exit]

def original (order : ISA.Endian) : List ISA.Byte :=
  ISA.Extended.toBytes order (readExit .w 0)

def relocated (order : ISA.Endian) (n : Nat) : List ISA.Byte :=
  ISA.Extended.toBytes order (readExit .dw (.ofNat 16 n))

/-- The extension still names the source member by access string "0:0". -/
def move (order : ISA.Endian) (dst : BTF.Graph) : Core.Result (List ISA.Byte) :=
  relocateBytes Core.Layouts.source dst { endian := order } Core.Layouts.metadata
    [112] (original order)

def config (order : ISA.Endian) : Extended.Config := { host := order, aligned := true }

/-- Two steps with helper and other optional families disabled. -/
def execute {σ : Type} (order : ISA.Endian) (code : List ISA.Byte)
    (world : Extended.World σ) (base : Nat) : Extended.RunResult σ :=
  Extended.runBytes (config order) .linux618 .disabled code Extended.noCalls 2
    (Extended.initial world (.ofNat 64 base))

/-- Only these bytes of the caller's memory are constrained. The span lies
below the reserved stack. Both read-only and writable cells are allowed. -/
structure FieldAt (order : ISA.Endian) (m : Extended.Memory) (addr count : Nat)
    (v : BitVec 32) : Prop where
  below : addr + count ≤ 2^32
  aligned : addr % count = 0
  cells : ∀ i < count, (m (addr + i)).byte? =
    some (Extended.byteAt (v.setWidth 64) (Extended.lane order count i))

/-- Exact final state for the load followed by a top-level exit. -/
def returned {σ : Type} (world : Extended.World σ) (base : Nat) (v : BitVec 32) :
    Extended.RunResult σ :=
  let s := Extended.initial world (.ofNat 64 base)
  let x := v.setWidth 64
  .stop (.exit x) { s with pc := 1, regs := s.regs.put 0 x }

/-- S contains only y. The root matches but the source field x is absent. -/
def noField : BTF.Graph :=
  ⟨[Core.Layouts.uint 4, ⟨1, .struct_ 4 false [⟨19, 1, 0, 0⟩]⟩], Core.Layouts.names⟩

def poisonCode (order : ISA.Endian) : List ISA.Byte :=
  ISA.Extended.toBytes order [.helper 195896080, .core .exit]

/-- Construct a field in otherwise arbitrary memory. -/
def place (order : ISA.Endian) (m : Extended.Memory) (addr count : Nat)
    (v : BitVec 32) : Extended.Memory :=
  m.replace addr count fun i =>
    .ro (Extended.byteAt (v.setWidth 64) (Extended.lane order count i))

end Silmaril.Machine.BPF.Portable
