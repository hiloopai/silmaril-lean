module

public import Silmaril.Machine.MemInterface.V2.Fence.Defs
public import Silmaril.Machine.MemInterface.FenceKind.Thms
public import Silmaril.X86.Atomic9.Defs

/-!
# x86-64 instance of the V2 memory interface

This file instantiates the Sail V2 memory interface for x86-64, using types
drawn from the tiny-x86 Sail model (rems-project/sail-tiny-x86, commit
229bd84..., interface.sail).  The categorical morphism structure is our own.

Note: `n` (byte count) and `nt` (capability-tag count) are per-command
indices, not part of `Config`.  The x86 config fixes `addrSize`, `addrSpace`,
`memAcc`, `abort`, and `barrier`, but does not constrain `nt` at the type
level.  Non-CHERI x86 callers would conventionally set `nt = 0` per command.

## Access descriptor

The tiny-x86 Sail model defines:
```sail
enum AccessType = { AccessType_IFETCH, AccessType_RW }

struct AccessDescriptor = {
  acctype  : AccessType,
  atomicop : bool,    -- is this part of a lock prefix / RMW sequence?
  read     : bool,    -- is this a read (or part of one)?
  write    : bool,    -- is this a write (or part of one)?
}
```

We reproduce this here as `X86AccessType` and `X86AccessDescriptor`.

## Configuration

Two instances are provided:

1. **`x86Config`**: the standard x86-64 V2 configuration.
   - `addrSize = 64`
   - `addrSpace = Unit` (flat virtual address space)
   - `memAcc = X86AccessDescriptor`
   - `abort = Unit` (no memory aborts in a user-mode model)
   - `barrier = X86FenceKind` (= `Silmaril.X86.Atomic9.FenceKind = {mfence, lfence, sfence}`)

2. **`noFenceConfig`**: the same configuration with no barrier operations.
   - `barrier = PEmpty` (the initial / empty type)

The injection `PEmpty ⟶ X86FenceKind` from `FenceKindCat.initialHom` induces the
embedding of the no-fence interface into the x86 interface.

## Access descriptor constructors

We provide the constructors from the Sail model for each concrete access kind:
`ifetchAcc`, `readAcc`, `writeAcc`, `atomicReadAcc`, `atomicWriteAcc`.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.X86

open MemInterface
open V2.Fence

/-! ## Access type -/

/-- The x86 access type (Sail: `AccessType`, tiny-x86 interface.sail). -/
inductive X86AccessType : Type where
  /-- Instruction-fetch access (`AccessType_IFETCH`). -/
  | ifetch
  /-- Data read or write access (`AccessType_RW`). -/
  | rw
  deriving DecidableEq, Repr

/-! ## Access descriptor -/

/-- The x86 access descriptor (Sail: `AccessDescriptor`, tiny-x86 interface.sail).

This is the `memAcc` type parameter of the V2 interface.  It records whether
the access is an instruction fetch or a data access, whether it is part of an
atomic operation, and whether it is a read and/or a write. -/
structure X86AccessDescriptor : Type where
  /-- The access type (fetch or data). -/
  acctype  : X86AccessType
  /-- `true` if this access is part of a locked/atomic sequence. -/
  atomicop : Bool
  /-- `true` if this access involves a read. -/
  read     : Bool
  /-- `true` if this access involves a write. -/
  write    : Bool
  deriving DecidableEq, Repr

/-- Instruction-fetch access descriptor (Sail: `create_iFetchAccessDescriptor`). -/
def ifetchAcc : X86AccessDescriptor where
  acctype  := .ifetch
  atomicop := false
  read     := true
  write    := false

/-- Normal data read access descriptor (Sail: `create_readAccessDescriptor`). -/
def readAcc : X86AccessDescriptor where
  acctype  := .rw
  atomicop := false
  read     := true
  write    := false

/-- Normal data write access descriptor (Sail: `create_writeAccessDescriptor`). -/
def writeAcc : X86AccessDescriptor where
  acctype  := .rw
  atomicop := false
  read     := false
  write    := true

/-- Atomic (lock-prefix) read access descriptor (Sail: `create_atomicReadAccessDescriptor`). -/
def atomicReadAcc : X86AccessDescriptor where
  acctype  := .rw
  atomicop := true
  read     := true
  write    := false

/-- Atomic (lock-prefix) write access descriptor (Sail: `create_atomicWriteAccessDescriptor`). -/
def atomicWriteAcc : X86AccessDescriptor where
  acctype  := .rw
  atomicop := true
  read     := false
  write    := true

/-! ## Access-kind classifiers -/

/-- `true` iff this is an explicit data access (not an instruction fetch).
Corresponds to Sail: `mem_acc_is_explicit acc = acc.acctype == AccessType_RW`. -/
def X86AccessDescriptor.isExplicit (acc : X86AccessDescriptor) : Bool :=
  acc.acctype == .rw

/-- `true` iff this is an instruction-fetch access.
Corresponds to Sail: `mem_acc_is_ifetch acc = acc.acctype == AccessType_IFETCH`. -/
def X86AccessDescriptor.isIfetch (acc : X86AccessDescriptor) : Bool :=
  acc.acctype == .ifetch

/-- Page-table walk access: always `false` for the flat x86 model.
Corresponds to Sail: `mem_acc_is_ttw _ = false`. -/
def X86AccessDescriptor.isTtw : X86AccessDescriptor → Bool := fun _ => false

/-- Relaxed access: always `true` (all x86 explicit accesses are relaxed in the
flat model).  Corresponds to Sail: `mem_acc_is_relaxed _ = true`. -/
def X86AccessDescriptor.isRelaxed : X86AccessDescriptor → Bool := fun _ => true

/-- Release-acquire (RCpc): always `false` for the x86 model (no such distinct
mode; x86 uses TSO with barriers).
Corresponds to Sail: `mem_acc_is_rel_acq_rcpc _ = false`. -/
def X86AccessDescriptor.isRelAcqRCpc : X86AccessDescriptor → Bool := fun _ => false

/-- Release-acquire (RCsc): always `false` for the x86 model.
Corresponds to Sail: `mem_acc_is_rel_acq_rcsc _ = false`. -/
def X86AccessDescriptor.isRelAcqRCsc : X86AccessDescriptor → Bool := fun _ => false

/-- Standalone (non-atomic) access.
Corresponds to Sail: `acc.acctype == AccessType_RW && !acc.atomicop`. -/
def X86AccessDescriptor.isStandalone (acc : X86AccessDescriptor) : Bool :=
  acc.acctype == .rw && !acc.atomicop

/-- Exclusive access: always `false` for the x86 user-mode model (no LL/SC).
Corresponds to Sail: `mem_acc_is_exclusive _ = false`. -/
def X86AccessDescriptor.isExclusive : X86AccessDescriptor → Bool := fun _ => false

/-- Atomic read-modify-write: corresponds to Sail `acc.acctype == RW && acc.atomicop`. -/
def X86AccessDescriptor.isAtomicRMW (acc : X86AccessDescriptor) : Bool :=
  acc.acctype == .rw && acc.atomicop

/-! ## Base and full configurations -/

/-- The x86-64 base configuration (without the barrier type).
Used to construct both the full `x86Config` and the `noFenceConfig`. -/
def x86BaseConfig : BaseConfig where
  addrSize  := 64
  addrSpace := Unit
  memAcc    := X86AccessDescriptor
  abort     := Unit

/-- The x86-64 barrier type: the three x86 fence kinds LFENCE, SFENCE, MFENCE.
Reuses `Silmaril.X86.Atomic9.FenceKind` defined from the x86 machine model. -/
abbrev X86FenceKind := Silmaril.X86.Atomic9.FenceKind

/-- The standard x86-64 V2 interface configuration.
Instantiates the Sail V2 interface for 64-bit flat virtual addresses,
the x86 access descriptor, unit aborts, and the three x86 fence kinds. -/
def x86Config : V2.Config := x86BaseConfig.withBarrier X86FenceKind

/-- The no-fence x86-64 V2 interface configuration.
Same as `x86Config` but with the barrier type `PEmpty` (no barrier operations
are expressible).  Useful for contexts where fences are not needed. -/
def noFenceConfig : V2.Config := x86BaseConfig.withBarrier PEmpty

/-! ## The x86 and no-fence interfaces -/

/-- The standard x86-64 V2 interface (with LFENCE/SFENCE/MFENCE). -/
def x86Interface : Interface := V2.interface x86Config

/-- The no-fence x86-64 V2 interface (barrier commands are impossible). -/
def noFenceInterface : Interface := V2.interface noFenceConfig

/-! ## Inclusion: no-fence ↪ x86 -/

/-- The morphism of fence-kind types induced by `PEmpty`'s initiality: the unique
injection `PEmpty ⟶ X86FenceKind`. -/
def noFenceToX86FenceKind :
    (⟨PEmpty⟩ : FenceKind.FenceKindCat) ⟶ (⟨X86FenceKind⟩ : FenceKind.FenceKindCat) :=
  FenceKind.FenceKindCat.initialHom ⟨X86FenceKind⟩

/-- The induced morphism from the no-fence interface to the x86 interface.

This is the image under `fenceFunctor x86BaseConfig` of the unique injection
`PEmpty ⟶ X86FenceKind`.  It maps every read/write command to itself; there
are no barrier commands in the source to map. -/
def noFenceToX86 : noFenceInterface ⟶ x86Interface :=
  (V2.Fence.fenceFunctor x86BaseConfig).map noFenceToX86FenceKind

end Silmaril.Machine.MemInterface.V2.X86
