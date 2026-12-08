module

public import Silmaril.Machine.MemInterface.V2.Defs
public import Silmaril.SSA.Sail.Defs

/-!
# Sail V2 memory dialect for LambdaSSA

A typed deep embedding of a **flat, zero-tag, single-byte** fragment of the Sail
V2 memory interface as a LambdaSSA dialect.  It extends the pure bitvector
dialect (`Silmaril.Sail.BitVec`) with three memory primitives:

| Primitive | Argument | Result |
|-----------|----------|--------|
| `load kind space`  | address `BitVec cfg.addrSize` | byte `BitVec 8` |
| `store kind space` | pair (address, byte)          | `Value.unit`   |
| `fence k`          | `Value.unit`                  | `Value.unit`   |

The oracle seam is `MemStep cfg σ`: a pure function that maps a `V2.Cmd` and
the current oracle state to a `V2.Reply` and the new state.  Abort handling
follows the **empty-relation convention**: if the oracle returns
`Except.error abort`, the `instrMem` relation is simply *false* for that
input, so no LambdaSSA execution exists when memory aborts.

The companion module `Silmaril.Machine.MemInterface.V2.Sail.Thms` proves that
`instrMem step` and the total run function `MemOp.run step` agree exactly.

## Reference

The tiny x86 Sail model (rems-project/sail-tiny-x86, 229bd84) uses a 64-bit
flat address space; the x86 fixture in `Thms` works at that width.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width word readWord w32 w64)

/-! ## Byte width -/

/-- 8-bit byte width, used as the result type of single-byte loads. -/
def w8 : Width := ⟨8, by omega⟩

/-! ## Byte/bitvector conversions -/

/-- Embed a `UInt8` as a `BitVec 8`.
    Both types are `Fin (2^8)` wrappers; this is the canonical isomorphism. -/
def u8ToBV (u : UInt8) : BitVec 8 := ⟨u.val⟩

/-- Embed a `BitVec 8` as a `UInt8`.
    Inverse of `u8ToBV`. -/
def bvToU8 (b : BitVec 8) : UInt8 := ⟨b.toFin⟩

/-! ## Oracle handler seam -/

/-- A **deterministic memory oracle** for `V2.Config cfg` over state `σ`.
    Given any V2 command `c`, it returns a reply of the right type and a new
    state.  Deterministic means no internal non-determinism; the caller may
    still observe `Except.error abort` from reads and writes if memory faults. -/
def MemStep (cfg : V2.Config) (σ : Type) : Type :=
  (c : V2.Cmd cfg) → σ → V2.Reply cfg c × σ

/-! ## Memory dialect primitives -/

/-- Memory dialect primitives parameterised by a V2 configuration.
    Each constructor carries the **static** access metadata (access kind,
    address space, barrier kind); the **dynamic** operands (address, data)
    are runtime values passed as `Value Atom` arguments to `instrMem`. -/
inductive MemOp (cfg : V2.Config) : Type where
  /-- Single-byte zero-tag load.
      Argument: address `BitVec cfg.addrSize`.
      Result:   data byte `BitVec 8`. -/
  | load  (kind : cfg.memAcc) (space : cfg.addrSpace)
  /-- Single-byte zero-tag store.
      Argument: `Value.pair` of address and data byte.
      Result:   `Value.unit`. -/
  | store (kind : cfg.memAcc) (space : cfg.addrSpace)
  /-- Barrier / fence.
      Argument: `Value.unit`.
      Result:   `Value.unit`. -/
  | fence (k : cfg.barrier)

/-! ## LambdaSSA instruction relation -/

/-- The LambdaSSA instruction relation for the memory dialect.

**Abort convention**: if the oracle returns `Except.error abort` the relation
is `False`, so the LambdaSSA program has no defined execution when memory aborts.

**Load**: the argument must be an address bitvector of width `cfg.addrSize`.
  `readWord` checks this at the value level.  The oracle must return
  `Except.ok r`, and the result is the first (and only) data byte of `r`.

**Store**: the argument must be a `pair (addr, byte)` where the address has
  width `cfg.addrSize` and the byte has width 8.  The oracle must return
  `Except.ok ()`.

**Fence**: the argument and result must both be `Value.unit`; the oracle always
  succeeds (barriers have reply type `Unit`). -/
def instrMem (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) :
    MemOp cfg → Value Atom → σ → Value Atom → σ → Prop
  | .load kind space, arg, s, result, s' =>
      ∃ (addr : BitVec cfg.addrSize) (r : V2.ReadResult 1 0),
        readWord ⟨cfg.addrSize, hAddr⟩ arg = some addr ∧
        step (.read 1 0 ⟨kind, addr, space⟩) s = (.ok r, s') ∧
        result = .atom ⟨w8, u8ToBV (r.bytes ⟨0, by omega⟩)⟩
  | .store kind space, arg, s, result, s' =>
      result = .unit ∧
      ∃ (addrVal byteVal : Value Atom) (addr : BitVec cfg.addrSize) (data : BitVec 8),
        arg = .pair addrVal byteVal ∧
        readWord ⟨cfg.addrSize, hAddr⟩ addrVal = some addr ∧
        readWord w8 byteVal = some data ∧
        step (.write 1 0 ⟨kind, addr, space⟩ (fun _ => bvToU8 data) Fin.elim0) s =
          (.ok (), s')
  | .fence k, arg, s, result, s' =>
      arg = .unit ∧ result = .unit ∧ (step (.barrier k) s).2 = s'

/-! ## Shallow semantics (total run function) -/

/-- Total shallow execution of a memory operation given an oracle.

Returns `none` when the argument has the wrong shape or when the oracle returns
`Except.error` (memory abort).  Agrees exactly with `instrMem` on all inputs;
the correspondence is proved in `Silmaril.Machine.MemInterface.V2.Sail.Thms`. -/
def MemOp.run (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ) :
    Option (Value Atom × σ) :=
  match op with
  | .load kind space =>
      match readWord ⟨cfg.addrSize, hAddr⟩ arg with
      | none => none
      | some addr =>
          let (reply, newState) := step (.read 1 0 ⟨kind, addr, space⟩) s
          match reply with
          | .ok r  => some (.atom ⟨w8, u8ToBV (r.bytes ⟨0, by omega⟩)⟩, newState)
          | .error _ => none
  | .store kind space =>
      match arg with
      | .pair addrVal byteVal =>
          match readWord ⟨cfg.addrSize, hAddr⟩ addrVal, readWord w8 byteVal with
          | some addr, some data =>
              let (reply, newState) :=
                step (.write 1 0 ⟨kind, addr, space⟩ (fun _ => bvToU8 data) Fin.elim0) s
              match reply with
              | .ok ()   => some (.unit, newState)
              | .error _ => none
          | _, _ => none
      | _ => none
  | .fence k =>
      match arg with
      | .unit => some (.unit, (step (.barrier k) s).2)
      | _     => none

end Silmaril.Machine.MemInterface.V2.Sail
