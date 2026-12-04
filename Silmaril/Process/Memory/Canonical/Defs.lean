module

public import Silmaril.Process.Memory
public import Silmaril.Machine.Memory

/-!
# The Process.Memory backing projection

`Process.Memory` keeps mapping metadata and a finite `ExtHashMap` backing. The
canonical machine memory is the value-only projection of that backing. This
module retains the region list beside the projection so recomposition does not
pretend that a value function can recover permissions, ordering, or boundaries.
-/

@[expose] public section

namespace Silmaril.Process.Memory

/-- Lossless byte conversion from the process backing to canonical values. -/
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

/-- Recompose a process memory from retained regions and a finite canonical backing.
The caller supplies finiteness through the concrete `ByteMemory` argument. -/
def recompose (regions : List Region) (bytes : ByteMemory) : Silmaril.Process.Memory :=
  ⟨regions, bytes⟩

/-- Replace the retained regions with a supplied finite backing map. The canonical backing in the projection is checked separately by `recomposeBacking_agrees`. -/
def recomposeBacking (projection : Projection) (bytes : ByteMemory) : Silmaril.Process.Memory :=
  recompose projection.regions bytes

/-- Pointwise agreement between a finite process backing and a canonical memory. -/
def BackingAgreement (memory : Silmaril.Process.Memory) (canonical : Silmaril.Machine.Memory) : Prop :=
  ∀ address, memory.backing.readByte? address = canonical.readByte? address

end Silmaril.Process.Memory
