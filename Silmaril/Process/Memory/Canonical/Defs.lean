module

public import Silmaril.Process.Memory
public import Silmaril.Machine.Memory.Defs

/-!
# The Process.Memory backing projection

`Process.Memory` keeps mapping metadata and a finite `ExtHashMap` backing. The
canonical machine memory is the value-only projection of that backing. This
module retains the ordered region list, including permissions and boundaries,
separately from the bytes.
-/

@[expose] public section

namespace Silmaril.Process.Memory

/-- Read the finite byte map independently of mappings and permissions.
Stored zero yields `some 0`. A hole yields `none` even in a readable region. -/
def backing (memory : Silmaril.Process.Memory) : Silmaril.Machine.Memory :=
  Silmaril.Machine.Memory.ofReader (fun address =>
    (memory.bytes.get? address).map UInt8.ofBitVec)

/-- The mapping metadata and value-only backing are separate projections. -/
structure Projection where
  regions : List Region
  backing : Silmaril.Machine.Memory

/-- Factor a process memory into its mapping metadata and canonical backing. -/
def project (memory : Silmaril.Process.Memory) : Projection :=
  ⟨memory.regions, memory.backing⟩

/-- Build a process memory from an ordered region list and a finite byte map. -/
def recompose (regions : List Region) (bytes : ByteMemory) : Silmaril.Process.Memory :=
  ⟨regions, bytes⟩

/-- Keep the regions and use the supplied byte map. Agreement with
`projection.backing` is a separate proof obligation. -/
def recomposeBacking (projection : Projection) (bytes : ByteMemory) : Silmaril.Process.Memory :=
  recompose projection.regions bytes

/-- Pointwise agreement between a finite process backing and a canonical memory. -/
def BackingAgreement (memory : Silmaril.Process.Memory) (canonical : Silmaril.Machine.Memory) : Prop :=
  ∀ address, memory.backing.readByte? address = canonical.readByte? address

end Silmaril.Process.Memory
