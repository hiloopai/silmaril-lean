module

public import Silmaril.X86.Ext.Store
public import Silmaril.X86.MemEvent.Defs

/-! # Checked x86-64 big-endian buffer leaves

The rules describe System V leaf bodies and the same two-instruction data
paths as fallthrough regions. Ordinary MOV and RET use the unaligned,
byte-permission semantics of `X86.Ext`. Each successful data access is
recorded separately from instruction fetches.
-/

@[expose] public section

namespace Silmaril.X86.BufferLeaf

open Silmaril.Process (Memory)
open Silmaril.X86.Ext (HoldsLE Loaded)
open Silmaril.X86.MemEvent (Event extAccesses)

/-- Each constructor selects both the accepted machine recipe and its contract. -/
inductive Rule where
  | get4
  | put4
  deriving DecidableEq

/-- The entire body, including RET. -/
def Rule.bytes : Rule → List Byte
  | .get4 => [0x8b, 0x07, 0x0f, 0xc8, 0xc3]
  | .put4 => [0x0f, 0xce, 0x89, 0x37, 0xc3]

/-- A claimed rule is accepted only for its complete encoding. -/
def check (rule : Rule) (code : List Byte) : Bool := code == rule.bytes

/-- How execution leaves the checked object. -/
inductive Boundary where
  | ret
  | fallthrough

/-- Bytes executed from an offset relative to an enclosing code anchor.
The bytes are the object's complete span, beginning at that offset. -/
structure Object where
  bytes : List Byte
  entryOffset : Nat := 0
  boundary : Boundary := .ret

/-- The object entry relative to the supplied runtime anchor. -/
def Object.entry (obj : Object) (base : Word) : Word :=
  base + BitVec.ofNat 64 obj.entryOffset

/-- Runtime binding of the final bytes, after any upstream relocation.
The entry computation must stay in range. -/
structure Object.BoundAt (obj : Object) (base : Word) (memory : Memory) : Prop where
  entry_eq : (obj.entry base).toNat = base.toNat + obj.entryOffset
  loaded : Loaded memory (obj.entry base) obj.bytes

/-- Whole-object recipe for the selected exit boundary. -/
def Rule.encoding (rule : Rule) : Boundary → List Byte
  | .ret => rule.bytes
  | .fallthrough => rule.bytes.take 4

/-- Check the final bytes against the rule and boundary declared by the object. -/
def checkObject (rule : Rule) (obj : Object) : Bool :=
  obj.bytes == rule.encoding obj.boundary

/-- Bytes in increasing-address order, with the most significant first. -/
def packBE (a b c d : Byte) : BitVec 32 := ((a ++ b) ++ c) ++ d

/-- The four bytes of an unsigned 32-bit value in increasing-address order. -/
def unpackBE (v : BitVec 32) : List Byte :=
  [v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

/-- The exact data access trace of a successful finite run through its return.
Each event list comes from the fetched instruction in the before-state. -/
inductive ReturnsWithAccesses (exit : Word) : MState → MState → List Event → Prop
  | ret {m t : MState}
      (fetch : Ext.fetch m.memory m.core.rip.toNat = .decoded .ret 1)
      (step : Ext.step exit m = .returned t) :
      ReturnsWithAccesses exit m t (extAccesses .ret m.core 1)
  | next {m mid t : MState} {i : Ext.Instr} {len : Nat} {later : List Event}
      (fetch : Ext.fetch m.memory m.core.rip.toNat = .decoded i len)
      (step : Ext.stepOpt exit m = some mid)
      (tail : ReturnsWithAccesses exit mid t later) :
      ReturnsWithAccesses exit m t (extAccesses i m.core len ++ later)

/-- Data accesses of a finite sequence of retired instructions. -/
inductive ContinuesWithAccesses (exit : Word) : MState → MState → List Event → Prop
  | nil (m : MState) : ContinuesWithAccesses exit m m []
  | next {m mid t : MState} {i : Ext.Instr} {len : Nat} {later : List Event}
      (fetch : Ext.fetch m.memory m.core.rip.toNat = .decoded i len)
      (step : Ext.stepOpt exit m = some mid)
      (tail : ContinuesWithAccesses exit mid t later) :
      ContinuesWithAccesses exit m t (extAccesses i m.core len ++ later)

/-- Disjoint half-open spans of natural addresses. -/
def Disjoint (a n b k : Nat) : Prop := a + n ≤ b ∨ b + k ≤ a

/-- The ABI entry state. The stack read requires backing and read permission
for all eight bytes. The stack increment stays in range. -/
structure Entry (m : MState) (entry exit : Word) : Prop where
  rip : m.core.rip = entry
  slot : HoldsLE m.memory (m.core.read .rsp).toNat 8 exit
  stackBound : (m.core.read .rsp).toNat + 8 < Silmaril.Process.addressLimit

/-- These are the only register changes. Updating RIP leaves flags and FS intact. -/
def returnCore (m : MState) (exit : Word) (reg : Reg) (value : Word) : State :=
  { (m.core.write reg value).write .rsp (m.core.read .rsp + 8#64) with rip := exit }

/-- The byte-swapped value in RSI after the store recipe. -/
def swappedArgument (m : MState) : Word :=
  let v := m.core.read .rsi
  (packBE (v.extractLsb' 0 8) (v.extractLsb' 8 8)
    (v.extractLsb' 16 8) (v.extractLsb' 24 8)).setWidth 64

/-- `get4` reads exactly four bytes at RDI and returns the unsigned big-endian
value in EAX (zero-extended). `put4` writes exactly four bytes at RDI from ESI
and leaves the byte-swapped, zero-extended value in RSI. In both cases RET reads
the caller's slot and advances RSP by eight. The store requires a writable
destination disjoint from that slot and from the function body. -/
def Effect (rule : Rule) (entry : Word) (code : List Byte) (m : MState) (exit : Word) : Prop :=
  let buf := (m.core.read .rdi).toNat
  let sp := (m.core.read .rsp).toNat
  match rule with
  | .get4 =>
    ∀ a b c d : Byte, m.memory.readBytes buf 4 = some [a, b, c, d] →
      ReturnsWithAccesses exit m
        ⟨returnCore m exit .rax ((packBE a b c d).setWidth 64), m.memory⟩
        [⟨.load, buf, 4, false⟩, ⟨.load, sp, 8, false⟩]
  | .put4 =>
    m.memory.Permitted .write buf 4 →
    Disjoint buf 4 sp 8 →
    Disjoint buf 4 entry.toNat code.length →
    ∃ after : Memory,
      ReturnsWithAccesses exit m
        ⟨returnCore m exit .rsi (swappedArgument m), after⟩
        [⟨.store, buf, 4, false⟩, ⟨.load, sp, 8, false⟩] ∧
      Ext.Stored m.memory after buf (unpackBE ((m.core.read .rsi).setWidth 32))

/-- The execution theorem takes the loaded code and the ABI entry state. -/
def Correct (rule : Rule) (entry : Word) (code : List Byte) : Prop :=
  ∀ (m : MState) (exit : Word), Loaded m.memory entry code → Entry m entry exit →
    Effect rule entry code m exit

/-- The inlined data path reaches the next PC with RSP unchanged.
The contract ends before executing the continuation. -/
def FallthroughEffect (rule : Rule) (entry : Word) (code : List Byte) (m : MState) : Prop :=
  let buf := (m.core.read .rdi).toNat
  let next := entry + 4
  match rule with
  | .get4 =>
    ∀ a b c d : Byte, m.memory.readBytes buf 4 = some [a, b, c, d] →
      ContinuesWithAccesses next m
        ⟨{ m.core.write .rax ((packBE a b c d).setWidth 64) with rip := next }, m.memory⟩
        [⟨.load, buf, 4, false⟩]
  | .put4 =>
    m.memory.Permitted .write buf 4 →
    Disjoint buf 4 entry.toNat code.length →
    ∃ after : Memory,
      ContinuesWithAccesses next m
        ⟨{ m.core.write .rsi (swappedArgument m) with rip := next }, after⟩
        [⟨.store, buf, 4, false⟩] ∧
      Ext.Stored m.memory after buf (unpackBE ((m.core.read .rsi).setWidth 32))

/-- Applying the downstream certificate takes a runtime binding of the object.
Only the RET boundary requires a live return slot. -/
def ObjectCorrect (rule : Rule) (obj : Object) : Prop :=
  ∀ (base : Word) (m : MState), obj.BoundAt base m.memory →
    let entry := obj.entry base
    match obj.boundary with
    | .ret => ∀ exit, Entry m entry exit → Effect rule entry obj.bytes m exit
    | .fallthrough =>
      m.core.rip = entry →
      entry.toNat + obj.bytes.length < Silmaril.Process.addressLimit →
      FallthroughEffect rule entry obj.bytes m

end Silmaril.X86.BufferLeaf
