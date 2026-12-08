module

public import Silmaril.Machine.MemInterface.V2.X86.Defs
public import Silmaril.X86.MemoryModel.Tso.Defs

/-!
# V2 × x86-TSO per-command bridge: definitions

This file defines two **typed-relation handlers** connecting the x86-64 V2 memory
interface (`Silmaril.Machine.MemInterface.V2.X86`) to the byte-granular operational
models (`Silmaril.X86.MemoryModel.Tso`):

| handler          | state carrier   | underlying model |
|------------------|-----------------|-----------------|
| `scHandler t`    | `Mem`           | `SCStep`         |
| `xTsoHandler t`  | `XState Tid`    | `XWeakStep`      |

A **handler** is a typed relation
  `(cmd : V2.Cmd cfg) → State → V2.Reply cfg cmd → State → Prop`
that relates the pre-state, issued command and obtained reply to the post-state.

## Supported operations

Both handlers support (with thread `t`):

- **Ordinary reads** `V2.Cmd.read n 0 req` where `req.accessKind.isStandalone = true`
  (non-atomic, non-fetch, explicit data access, `nt = 0`).
  Reply `.ok r` witnesses that the memory held the read bytes; reply `.error ()` witnesses
  a memory hole.
- **Ordinary writes** `V2.Cmd.write n 0 req data _` where `req.accessKind.isStandalone`.
  Reply is always `.ok ()` (no aborts in the flat user-mode x86 model for writes).
- **MFENCE** `V2.Cmd.barrier X86FenceKind.mfence`.
  Reply is `()`.

## Unsupported operations (relation is empty)

- Commands with `nt ≥ 1` (CHERI capability tags).
- Non-standalone access descriptors (atomic-half, instruction-fetch, page-table-walk).
- **LFENCE** and **SFENCE**: the byte-granular TSO model has no corresponding step;
  leaving them unsupported is strictly honest.  An overriding caller may add them separately.

## Byte/UInt8 conversions

The V2 interface uses `UInt8` values; the byte-granular models use `Byte = BitVec 8`.
The helpers `byteToUInt8`, `uInt8ToByte`, `readResultToBytes`, `bytesToReadResult`, and
`dataToBytes` mediate between the two, using the standard `UInt8.ofBitVec` / `UInt8.toBitVec`
isomorphism.

## Comparison

`scHandler` and `xTsoHandler` share the same interface but differ in state.
The key theorem `sc_to_tso_handler` (in `Thms.lean`) shows that an SC handler step
embeds into a TSO handler step from the `xembed`-lifted state.  Conversely,
`sb_mfence_forbidden` from `Silmaril.X86.MemoryModel.Tso.Thms` witnesses that TSO
fence steps cannot freely erase — sharpening the asymmetry between the two handlers.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.X86.Bridge

open Silmaril.X86.MemoryModel.Tso
open Silmaril.Machine.MemInterface.V2.X86

/-! ## Byte/UInt8 conversions -/

/-- Convert a `Byte` (= `BitVec 8`) to `UInt8` via the standard isomorphism. -/
abbrev byteToUInt8 (b : Byte) : UInt8 := UInt8.ofBitVec b

/-- Convert a `UInt8` to a `Byte` (= `BitVec 8`) via the standard isomorphism. -/
abbrev uInt8ToByte (u : UInt8) : Byte := u.toBitVec

/-- Convert a `ReadResult n 0` to a list of `n` bytes.
The capability-tag field is vacuous (`nt = 0`). -/
def readResultToBytes (n : Nat) (r : V2.ReadResult n 0) : List Byte :=
  List.ofFn fun i => uInt8ToByte (r.bytes i)

/-- Convert a list of bytes to a `ReadResult n 0` given a proof that the list has length `n`.
Capability tags are vacuously set by `Fin.elim0`. -/
def bytesToReadResult {n : Nat} (bs : List Byte) (h : bs.length = n) : V2.ReadResult n 0 where
  bytes := fun i => byteToUInt8 (bs.get (i.cast h.symm))
  tags  := Fin.elim0

/-- Convert a data function `Fin n → UInt8` to a list of `n` bytes. -/
def dataToBytes (n : Nat) (data : Fin n → UInt8) : List Byte :=
  List.ofFn fun i => uInt8ToByte (data i)

/-! ## SC handler -/

/-- The byte-granular SC handler for the x86-64 V2 interface, indexed by thread `t`.

**Supported** (non-empty relation):
- `read n 0 req` with `req.accessKind.isStandalone`: ordinary data read.
  `.ok r` ↔ `readMem m a n = some (readResultToBytes n r)` and `m' = m`.
  `.error ()` ↔ `readMem m a n = none` and `m' = m`.
- `write n 0 req data _` with `req.accessKind.isStandalone`: ordinary data write.
  Reply is always `.ok ()`; `m'` is `writeMem m a (dataToBytes n data)`.
- `barrier .mfence`: maps to `SCStep.fence` (identity step).

**Unsupported** (empty / `False`): `nt ≥ 1`, non-standalone accesses, LFENCE, SFENCE.
-/
def scHandler {Tid : Type} (t : Tid) :
    (cmd : V2.Cmd x86Config) → Mem → V2.Reply x86Config cmd → Mem → Prop
  | .read n 0 req, m, reply, m' =>
      m' = m ∧ req.accessKind.isStandalone = true ∧
        match reply with
        | .ok r    => readMem m req.address.toNat n = some (readResultToBytes n r)
        | .error () => readMem m req.address.toNat n = none
  | .read _ _ _, _, _, _ => False
  | .write n 0 req data _, m, reply, m' =>
      req.accessKind.isStandalone = true ∧ reply = .ok () ∧
        m' = writeMem m req.address.toNat (dataToBytes n data)
  | .write _ _ _ _ _, _, _, _ => False
  | .barrier .mfence, m, (), m' => SCStep m (.fence t) m'
  | .barrier .lfence, _, _, _ => False
  | .barrier .sfence, _, _, _ => False

/-! ## x86-TSO handler -/

/-- The byte-granular x86-TSO handler for the x86-64 V2 interface, indexed by thread `t`.

**Supported** (non-empty relation):
- `read n 0 req` with `req.accessKind.isStandalone`: ordinary data read via `XWeakStep`.
  `.ok r` ↔ `XWeakStep s (.load t a (readResultToBytes n r)) s'`.
  `.error ()` ↔ `readView s t a n = none ∧ s' = s` (memory hole, no step taken).
- `write n 0 req data _` with `req.accessKind.isStandalone`: ordinary store via `XWeakStep`.
  Reply is always `.ok ()`; the transition is `XWeakStep s (.store t a (dataToBytes n data)) s'`.
- `barrier .mfence`: maps to `XWeakStep s (.fence t) s'`.

**Unsupported** (empty / `False`): `nt ≥ 1`, non-standalone accesses, LFENCE, SFENCE.
-/
def xTsoHandler {Tid : Type} [DecidableEq Tid] (t : Tid) :
    (cmd : V2.Cmd x86Config) → XState Tid → V2.Reply x86Config cmd → XState Tid → Prop
  | .read n 0 req, s, reply, s' =>
      req.accessKind.isStandalone = true ∧
        match reply with
        | .ok r    => XWeakStep s (.load t req.address.toNat (readResultToBytes n r)) s'
        | .error () => readView s t req.address.toNat n = none ∧ s' = s
  | .read _ _ _, _, _, _ => False
  | .write n 0 req data _, s, reply, s' =>
      req.accessKind.isStandalone = true ∧ reply = .ok () ∧
        XWeakStep s (.store t req.address.toNat (dataToBytes n data)) s'
  | .write _ _ _ _ _, _, _, _ => False
  | .barrier .mfence, s, (), s' => XWeakStep s (.fence t) s'
  | .barrier .lfence, _, _, _ => False
  | .barrier .sfence, _, _, _ => False

end Silmaril.Machine.MemInterface.V2.X86.Bridge
