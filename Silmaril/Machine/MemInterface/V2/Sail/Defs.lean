module

public import Silmaril.Machine.MemInterface.V2.Defs
public import Silmaril.SSA.Sail.Defs

/-!
# Sail V2 memory dialect for LambdaSSA

A typed deep embedding of a **flat, zero-tag, single-byte** fragment of the
Sail V2 memory interface as a LambdaSSA dialect.  It extends the pure
bitvector dialect (`Silmaril.Sail.BitVec`) with three memory primitives and
lifts them into the stateful LambdaSSA evaluation machinery.

## Primitives

| Primitive | Argument | Result |
|-----------|----------|--------|
| `load kind space` | address `BitVec cfg.addrSize` | byte `BitVec 8` |
| `store kind space` | `pair(addr, byte)` | `Value.unit` |
| `fence k` | `Value.unit` | `Value.unit` |

## Oracle seam

`MemStep cfg σ` is a pure total function threading oracle state `σ`.  Abort
(`Except.error`) is handled by the **empty-relation convention**: if the oracle
aborts, `instrMem` is `False` and `MemOp.run` returns `none` — no LambdaSSA
execution exists when memory aborts.

## Block embedding

`MemBlock cfg` is a straight-line sequence of memory let-bindings (using
untyped de Bruijn indices into `Semantics.Env Atom`).  It has:
- a **shallow semantics** `MemBlock.denote` (sequential `MemOp.run` chaining),
- a **LambdaSSA lowering** `MemBlock.toLambdaSSA : Tm (MemOp cfg)`,
- a **correctness theorem** (`V2.Sail.Thms`):
  `Tm.Eval (instrMem cfg hAddr step) env block.toLambdaSSA s result s' ↔
   block.denote cfg hAddr step env s = some (result, s')`.

## Reference

Tiny x86 (rems-project/sail-tiny-x86, 229bd84) uses a 64-bit flat address
space; the x86 fixture in `Thms` works at that width with a concrete
load/store/fence block.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord w32 w64)

/-! ## Byte width -/

/-- 8-bit byte width, used as the result type of single-byte loads. -/
def w8 : Width := ⟨8, by omega⟩

/-! ## Byte/bitvector conversions -/

/-- Embed a `UInt8` as a `BitVec 8` (canonical isomorphism). -/
def u8ToBV (u : UInt8) : BitVec 8 := ⟨u.val⟩

/-- Embed a `BitVec 8` as a `UInt8`.  Inverse of `u8ToBV`. -/
def bvToU8 (b : BitVec 8) : UInt8 := ⟨b.toFin⟩

/-! ## Oracle handler seam -/

/-- A **deterministic memory oracle** for `V2.Config cfg` over state `σ`.
Given any V2 command `c`, returns a reply of the right dependent type and a
new state.  Deterministic: no internal non-determinism; the caller may still
see `Except.error abort` from reads and writes if memory faults. -/
def MemStep (cfg : V2.Config) (σ : Type) : Type :=
  (c : V2.Cmd cfg) → σ → V2.Reply cfg c × σ

/-! ## Memory dialect primitives -/

/-- Memory dialect primitives parameterised by a V2 configuration.
Each constructor carries the **static** access metadata (access kind,
address space, barrier kind); the **dynamic** operands (address, data)
are runtime `Value Atom` arguments passed at evaluation time. -/
inductive MemOp (cfg : V2.Config) : Type where
  /-- Single-byte zero-tag load.
      Argument: `Value.atom ⟨addrSize, addr⟩`.  Result: `Value.atom ⟨8, byte⟩`. -/
  | load  (kind : cfg.memAcc)   (space : cfg.addrSpace)
  /-- Single-byte zero-tag store.
      Argument: `Value.pair addrVal byteVal`.  Result: `Value.unit`. -/
  | store (kind : cfg.memAcc)   (space : cfg.addrSpace)
  /-- Barrier / fence.  Argument: `Value.unit`.  Result: `Value.unit`. -/
  | fence (k : cfg.barrier)

/-! ## LambdaSSA instruction relation -/

/-- The LambdaSSA instruction relation for the memory dialect.

This is the `instr`-shape predicate consumed by `Semantics.Tm.Eval`:
```
instrMem cfg hAddr step :
  MemOp cfg → Value Atom → σ → Value Atom → σ → Prop
```

**Abort convention**: if the oracle returns `Except.error abort` the relation
is `False`, so the LambdaSSA program has no defined execution when memory
aborts. -/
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

Returns `none` on wrong argument shape or oracle abort.  Agrees exactly with
`instrMem` (proved in `Silmaril.Machine.MemInterface.V2.Sail.Thms`). -/
def MemOp.run (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ) :
    Option (Value Atom × σ) :=
  match op with
  | .load kind space =>
      match readWord ⟨cfg.addrSize, hAddr⟩ arg with
      | none      => none
      | some addr =>
          let (reply, s') := step (.read 1 0 ⟨kind, addr, space⟩) s
          match reply with
          | .ok r    => some (.atom ⟨w8, u8ToBV (r.bytes ⟨0, by omega⟩)⟩, s')
          | .error _ => none
  | .store kind space =>
      match arg with
      | .pair addrVal byteVal =>
          match readWord ⟨cfg.addrSize, hAddr⟩ addrVal, readWord w8 byteVal with
          | some addr, some data =>
              let (reply, s') :=
                step (.write 1 0 ⟨kind, addr, space⟩ (fun _ => bvToU8 data) Fin.elim0) s
              match reply with
              | .ok ()   => some (.unit, s')
              | .error _ => none
          | _, _ => none
      | _ => none
  | .fence k =>
      match arg with
      | .unit => some (.unit, (step (.barrier k) s).2)
      | _     => none

/-! ## Memory block: source representation -/

/-- A straight-line sequence of memory let-bindings, using **untyped de Bruijn
indices** into `Semantics.Env Atom`.

Each constructor binds one new value at index 0 (most recent) and shifts
the previously bound values by one.  `yield i` returns the value at index `i`.

This is the source-level deep embedding that is lowered to `Tm (MemOp cfg)`
by `MemBlock.toLambdaSSA`. -/
inductive MemBlock (cfg : V2.Config) : Type where
  /-- Yield the value at de Bruijn index `i` in the current environment. -/
  | yield (i : Nat) : MemBlock cfg
  /-- Load a byte from the address at index `addrIdx`; bind the result. -/
  | letLoad  (kind : cfg.memAcc) (space : cfg.addrSpace)
             (addrIdx : Nat) (rest : MemBlock cfg) : MemBlock cfg
  /-- Store a byte; the address is at `addrIdx`, the data at `dataIdx`.
      Binds `Value.unit` as the result. -/
  | letStore (kind : cfg.memAcc) (space : cfg.addrSpace)
             (addrIdx dataIdx : Nat) (rest : MemBlock cfg) : MemBlock cfg
  /-- Barrier/fence.  Binds `Value.unit` as the result. -/
  | letFence (k : cfg.barrier) (rest : MemBlock cfg) : MemBlock cfg

/-! ## Block denotation (shallow, sequential) -/

/-- Sequential denotation of a `MemBlock` (Kleisli chain of `MemOp.run`):
each operation runs `MemOp.run`, threading the oracle state `s` through.
The result of each step is bound into the environment at index 0.
Returns `none` if any step aborts or has a bad argument shape.

Note: `MemOp.run store` always returns `Value.unit` on success (by definition),
and `MemOp.run fence` likewise; the environment accordingly holds `.unit` at
those binding sites.  This invariant is a property of `MemOp.run`, not
enforced structurally here. -/
def MemBlock.denote (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) :
    MemBlock cfg → σ → Option (Value Atom × σ)
  | .yield i,                       s => some (env i, s)
  | .letLoad kind space ai rest,    s =>
      match MemOp.run cfg hAddr step (.load kind space) (env ai) s with
      | none         => none
      | some (v, s') => rest.denote cfg hAddr step (extend env v) s'
  | .letStore kind space ai di rest, s =>
      match MemOp.run cfg hAddr step (.store kind space) (.pair (env ai) (env di)) s with
      | none         => none
      | some (v, s') => rest.denote cfg hAddr step (extend env v) s'
  | .letFence k rest,               s =>
      match MemOp.run cfg hAddr step (.fence k) .unit s with
      | none         => none
      | some (v, s') => rest.denote cfg hAddr step (extend env v) s'

/-! ## LambdaSSA lowering -/

/-- Lower a `MemBlock` to a LambdaSSA term `Tm (MemOp cfg)`.

Each `letLoad/letStore/letFence` becomes a `Tm.let₁` binding a `Tm.op`
application; `yield i` becomes `Tm.var i`. -/
def MemBlock.toLambdaSSA (cfg : V2.Config) : MemBlock cfg → Tm (MemOp cfg)
  | .yield i                      => .var i
  | .letLoad kind space ai rest   =>
      .let₁ (.op (.load kind space) (.var ai))
            (rest.toLambdaSSA cfg)
  | .letStore kind space ai di rest =>
      .let₁ (.op (.store kind space) (.pair (.var ai) (.var di)))
            (rest.toLambdaSSA cfg)
  | .letFence k rest              =>
      .let₁ (.op (.fence k) .unit)
            (rest.toLambdaSSA cfg)

/-- Wrap a `MemBlock` lowering as a single-exit LambdaSSA region
(label 0, no cfg). -/
def MemBlock.toRegion (cfg : V2.Config) (block : MemBlock cfg) : Region (MemOp cfg) :=
  .br 0 (block.toLambdaSSA cfg)

end Silmaril.Machine.MemInterface.V2.Sail
