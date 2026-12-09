module

public import Silmaril.Machine.MemInterface.Defs

/-!
# Sail V2 memory interface

This file models the Sail V2 concurrency interface from rems-project/sail,
commit e9e7eb3..., lib/concurrency_interface/read_write_v2.sail and barrier.sail.

The V2 interface is parametric in:
- `addrSize : ℕ` — address size in bits (64 for x86)
- `addrSpace : Type` — address-space tag (Secure/NonSecure for Arm; `Unit` for x86)
- `memAcc : Type` — architecture-specific access descriptor
- `abort : Type` — memory abort / access failure type
- `barrier : Type` — barrier / fence kind type (from the separate `sail_barrier` outcome)

A `V2Config` bundles these five parameters.  `v2Interface` turns a `V2Config`
into a `MemInterface.Interface`.

## Commands

Three Sail outcomes map to three command constructors:
- `sail_mem_read`  → `V2Cmd.read n nt req`  (n data bytes, nt capability tags)
- `sail_mem_write` → `V2Cmd.write n nt req data tags`
- `sail_barrier`   → `V2Cmd.barrier k`

## Reply types

| command | reply type |
|---------|-----------|
| `read n nt req` | `Except abort (ReadResult n nt)` |
| `write n nt req data tags` | `Except abort Unit` |
| `barrier k` | `Unit` |

where `ReadResult n nt = (Fin n → UInt8) × (Fin nt → Bool)` packages the n bytes
and nt capability tags returned.

## Deliberate omissions

Compared with the full Sail V2 source, the following are omitted:
- **`sail_mem_address_announce`**: a Sail function that Isla hooks for address
  tracking; its default body in the reference model is a no-op, but it is not
  guaranteed to be unit-effect in all implementations.  Omitted here because it
  carries no abstract-interface obligation.
- **`__monomorphize_reads/writes`**: Isla-specific registers; not part of the
  abstract interface.
- **CHERI flag and `cap_size_log`**: CHERI tag counts are present in the type
  parameters (`nt` counts capability tags per access), but no CHERI-specific
  elaboration is added.  `n` and `nt` are **per-command indices**, not part of
  `Config`; the x86 config does not restrict `nt` at the type level.  Callers
  not modelling CHERI would conventionally set `nt = 0` per command.
- **Access-kind classifier methods** (`mem_acc_is_explicit`, etc.): these are
  part of the **implementation** of a particular V2 outcome instance, not the
  abstract interface.  They appear in the x86 instance (`V2/X86/Defs.lean`).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2

open MemInterface

/-! ## V2 configuration -/

/-- The five parameters of the Sail V2 memory interface. -/
structure Config where
  /-- Address size in bits (e.g. 64 for x86-64). -/
  addrSize : ℕ
  /-- Address-space tag (e.g. `Unit` for a flat address space, or Secure/NS for Arm). -/
  addrSpace : Type
  /-- Architecture-specific access descriptor (the `mem_acc` parameter). -/
  memAcc : Type
  /-- Memory abort / access-failure type (the `abort` parameter). -/
  abort : Type
  /-- Barrier / fence kind type (the `'barrier` parameter of `sail_barrier`). -/
  barrier : Type

/-! ## Memory request (Sail's `Mem_request`) -/

/-- A memory request (Sail's `Mem_request('n, 'nt, 'addr_size, 'addr_space, 'mem_acc)`).

The byte count `n` and tag count `nt` are fixed by the type parameters.  The
`address` field is a `BitVec` of the declared size.  Setting `nt = 0` gives the
non-CHERI case; the actual CHERI machinery is not modelled here. -/
structure MemRequest (n nt : ℕ) (addrSize : ℕ) (addrSpace memAcc : Type) where
  /-- Architecture-specific access descriptor (Sail: `access_kind`). -/
  accessKind   : memAcc
  /-- Memory address (Sail: `address : bits('addr_size)`). -/
  address      : BitVec addrSize
  /-- Address-space tag (Sail: `address_space`). -/
  addressSpace : addrSpace

/-! ## Reply: read result -/

/-- The data returned by a read: `n` data bytes and `nt` capability tags. -/
structure ReadResult (n nt : ℕ) where
  /-- The `n` data bytes, indexed 0 .. n-1. -/
  bytes : Fin n → UInt8
  /-- The `nt` capability tags (all `false` when CHERI is off). -/
  tags  : Fin nt → Bool

/-! ## Commands and replies -/

/-- The commands of the V2 interface. -/
inductive Cmd (cfg : Config) : Type where
  /-- `sail_mem_read`: read `n` bytes and `nt` capability tags. -/
  | read  (n nt : ℕ) : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc → Cmd cfg
  /-- `sail_mem_write`: write `n` bytes and `nt` capability tags. -/
  | write (n nt : ℕ) : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc →
                        (Fin n → UInt8) → (Fin nt → Bool) → Cmd cfg
  /-- `sail_barrier`: issue a barrier of kind `k`. -/
  | barrier : cfg.barrier → Cmd cfg

/-- The reply type for each V2 command.

- `read` → `Except abort (ReadResult n nt)`: either a memory abort or the data.
- `write` → `Except abort Unit`: either a memory abort or success.
- `barrier` → `Unit`: barriers always succeed (the ordering effect is external).
-/
def Reply (cfg : Config) : Cmd cfg → Type
  | .read  n nt _ => Except cfg.abort (ReadResult n nt)
  | .write _ _ _ _ _ => Except cfg.abort Unit
  | .barrier _ => Unit

/-! ## V2 as a `MemInterface.Interface` -/

/-- The `MemInterface.Interface` induced by a V2 configuration.
The commands are the three V2 operations; the replies are as above.

Marked `@[reducible]` so that `(interface cfg).Cmd` and `(interface cfg).Reply`
reduce to `Cmd cfg` and `Reply cfg` in the kernel.  This is needed for `rfl`
proofs in functors such as `fenceFunctor` whose `map_id`/`map_comp` obligations
contain pattern matches on `V2.Cmd` constructors that must fire at kernel-reduction
time. -/
@[reducible] def interface (cfg : Config) : Interface :=
  ⟨Cmd cfg, Reply cfg⟩

end Silmaril.Machine.MemInterface.V2
