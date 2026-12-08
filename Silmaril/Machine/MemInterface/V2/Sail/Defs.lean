module

public import Silmaril.Machine.MemInterface.V2.Defs
public import Silmaril.SSA.Sail.Defs

/-!
# Sail V2 memory dialect for LambdaSSA

The dialect reuses the Sail bitvector value representation. A load reads one
byte at a configured address, a store writes one byte, and a fence issues a
barrier. All reads and writes carry zero capability tags.

`MemStep` is a deterministic handler. A malformed operand or a memory abort
gives `none` in `MemOp.run` and admits no `instrMem` transition.

`MemBlock` binds each result at index zero. `MemBlock.WellTyped` checks the
indices against a context of LambdaSSA types. Theorems in `Sail.Thms` show
that lowering preserves typing and agrees with sequential execution in every
environment.

The 64-bit example uses the access descriptors and fence kinds of
[REMS tiny x86](https://github.com/rems-project/sail-tiny-x86/tree/229bd8448937042baa51b0a2d14bc437929b0dce).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord)

/-! ## Byte width -/

/-- 8-bit byte width, used as the result type of single-byte loads. -/
def w8 : Width := ⟨8, by omega⟩

/-! ## Byte/bitvector conversions -/

/-- Embed a `UInt8` as a `BitVec 8` (canonical isomorphism). -/
def u8ToBV (u : UInt8) : BitVec 8 := u.toBitVec

/-- Embed a `BitVec 8` as a `UInt8`.  Inverse of `u8ToBV`. -/
def bvToU8 (b : BitVec 8) : UInt8 := UInt8.ofBitVec b

/-! ## Memory handler -/

/-- Answer each V2 command and return the next state. Reads and writes may
return an abort in their reply. -/
abbrev MemStep (cfg : V2.Config) (σ : Type) : Type :=
  (c : V2.Cmd cfg) → σ → V2.Reply cfg c × σ

/-! ## Memory dialect primitives -/

/-- Memory dialect primitives parameterised by a V2 configuration.
Each constructor carries the **static** access metadata (access kind,
address space, barrier kind); the **dynamic** operands (address, data)
are runtime `Value Atom` arguments passed at evaluation time. -/
inductive MemOp (cfg : V2.Config) : Type where
  /-- Read a byte at the supplied address. -/
  | load  (kind : cfg.memAcc)   (space : cfg.addrSpace)
  /-- Write the byte in the address and byte pair, returning unit. -/
  | store (kind : cfg.memAcc)   (space : cfg.addrSpace)
  /-- Issue a barrier with unit input and output. -/
  | fence (k : cfg.barrier)

/-- LambdaSSA operand and result types at the configured address width. -/
@[instance_reducible] def MemOp.signature (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) :
    HasTy (MemOp cfg) (Ty Width) where
  src
    | .load ..  => .base ⟨cfg.addrSize, hAddr⟩
    | .store .. => .product (.base ⟨cfg.addrSize, hAddr⟩) (.base w8)
    | .fence .. => .unit
  trg
    | .load ..  => .base w8
    | .store .. => .unit
    | .fence .. => .unit

/-! ## LambdaSSA instruction relation -/

/-- A successful instruction transition relates the operand and initial state
to the result and final state. A memory abort has no such transition. -/
def instrMem (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) :
    MemOp cfg → Value Atom → σ → Value Atom → σ → Prop
  | .load kind space, arg, s, result, s' =>
      ∃ (addr : BitVec cfg.addrSize) (r : V2.ReadResult 1 0),
        readWord ⟨cfg.addrSize, hAddr⟩ arg = some addr ∧
        step (.read 1 0 ⟨kind, addr, space⟩) s = (.ok r, s') ∧
        result = .atom ⟨w8, u8ToBV (r.bytes 0)⟩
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
          | .ok r    => some (.atom ⟨w8, u8ToBV (r.bytes 0)⟩, s')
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

/-- A straight-line sequence of memory let-bindings, using de Bruijn
indices into `Semantics.Env Atom`.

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

/-- Each index must name an operand of the expected type in the current
context. A load binds a byte, while a store or fence binds unit. -/
def MemBlock.WellTyped (cfg : V2.Config) (hAddr : 0 < cfg.addrSize)
    (Γ : List (Ty Width)) (out : Ty Width) : MemBlock cfg → Prop
  | .yield i => At Γ i out
  | .letLoad _ _ ai rest =>
      At Γ ai (.base ⟨cfg.addrSize, hAddr⟩) ∧ rest.WellTyped cfg hAddr (.base w8 :: Γ) out
  | .letStore _ _ ai di rest =>
      At Γ ai (.base ⟨cfg.addrSize, hAddr⟩) ∧ At Γ di (.base w8) ∧
      rest.WellTyped cfg hAddr (.unit :: Γ) out
  | .letFence _ rest => rest.WellTyped cfg hAddr (.unit :: Γ) out

/-! ## Block denotation -/

/-- Execute the block in order, binding each result at index zero.
A malformed operand or an abort at any step gives `none`. -/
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
