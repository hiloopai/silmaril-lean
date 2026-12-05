module

public import Silmaril.X86.BufferLeaf.Defs

/-! # Pinned `-O0` leaves that spill to the frame

At `-O0`, GCC stores each argument in the frame after the
`push rbp; mov rbp, rsp` prologue and reloads it at each use. A leaf makes no
call, so it keeps these slots below RSP, in the red zone. This topic pins three
such bodies from the SQLite 3.54.1 default x86-64 `-O0` unstripped
`libsqlite3.so`, byte for byte, as `BufferLeaf` pins its `-O2` recipes:

| Rule | C function | Bytes | Frame |
| --- | --- | --- | --- |
| `get4` | `sqlite3Get4byte` | 24 | 32 |
| `put4` | `sqlite3Put4byte` | 31 | 36 |
| `setlkTimeout` | `sqlite3_setlk_timeout` | 34 | 24 |

The frame is the span below the entry RSP that the body writes: the saved RBP
and the spill slots at negative offsets from RBP. Each contract lists the exact
data accesses, fixes the registers at the return, and bounds the memory writes
to the frame and, for `put4`, the destination buffer.
-/

@[expose] public section

namespace Silmaril.X86.FramedLeaf.Spill

open Silmaril.X86.BufferLeaf (ReturnsWithAccesses Entry Disjoint packBE unpackBE returnCore
  swappedArgument)
open Silmaril.X86.MemEvent (Event)
open Silmaril.Process (Memory)

/-- Each constructor selects both the pinned body and its contract. -/
inductive Rule where
  | get4
  | put4
  | setlkTimeout
  deriving DecidableEq, Repr

/-- The entire body, including the prologue, the epilogue and RET. -/
def Rule.bytes : Rule → List Byte
  | .get4 =>
    [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xe8, 0x48, 0x8b, 0x45, 0xe8, 0x8b, 0x00,
      0x89, 0x45, 0xfc, 0x8b, 0x45, 0xfc, 0x0f, 0xc8, 0x5d, 0xc3]
  | .put4 =>
    [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xe8, 0x89, 0x75, 0xe4, 0x8b, 0x45, 0xe4,
      0x0f, 0xc8, 0x89, 0x45, 0xfc, 0x8b, 0x55, 0xfc, 0x48, 0x8b, 0x45, 0xe8, 0x89, 0x10,
      0x90, 0x5d, 0xc3]
  | .setlkTimeout =>
    [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0x7d, 0xf8, 0x89, 0x75, 0xf4, 0x89, 0x55, 0xf0,
      0x83, 0x7d, 0xf4, 0xff, 0x7d, 0x07, 0xb8, 0x19, 0x00, 0x00, 0x00, 0xeb, 0x05, 0xb8,
      0x00, 0x00, 0x00, 0x00, 0x5d, 0xc3]

/-- The number of bytes below the entry RSP that the body writes. -/
def Rule.frameSize : Rule → Nat
  | .get4 => 32
  | .put4 => 36
  | .setlkTimeout => 24

/-- A claimed rule is accepted only for its complete encoding. -/
def check (rule : Rule) (code : List Byte) : Bool := code == rule.bytes

/-- The frame of `rule` entered in `m`: the span below the entry RSP. -/
def InFrame (rule : Rule) (m : MState) (address : Nat) : Prop :=
  (m.core.read .rsp).toNat - rule.frameSize ≤ address ∧ address < (m.core.read .rsp).toNat

/-- The frame is readable and writable, and apart from the body, so a spill
cannot change an instruction that is fetched later. -/
structure FrameReady (rule : Rule) (m : MState) (entry : Word) : Prop where
  room : rule.frameSize ≤ (m.core.read .rsp).toNat
  writable : m.memory.Permitted .write ((m.core.read .rsp).toNat - rule.frameSize) rule.frameSize
  readable : m.memory.Permitted .read ((m.core.read .rsp).toNat - rule.frameSize) rule.frameSize
  apart : Disjoint ((m.core.read .rsp).toNat - rule.frameSize) rule.frameSize entry.toNat
    rule.bytes.length

/-- `sqlite3Get4byte`: save RBP, spill RDI, reload it, load the four buffer
bytes, spill and reload the value, swap it, restore RBP and return. -/
def get4Accesses (sp buf : Nat) : List Event :=
  [⟨.store, sp - 8, 8, false⟩, ⟨.store, sp - 32, 8, false⟩, ⟨.load, sp - 32, 8, false⟩,
    ⟨.load, buf, 4, false⟩, ⟨.store, sp - 12, 4, false⟩, ⟨.load, sp - 12, 4, false⟩,
    ⟨.load, sp - 8, 8, false⟩, ⟨.load, sp, 8, false⟩]

/-- `sqlite3Put4byte`: save RBP, spill RDI and ESI, reload and swap ESI, spill
and reload the swapped value, reload RDI, store the four buffer bytes, restore
RBP and return. -/
def put4Accesses (sp buf : Nat) : List Event :=
  [⟨.store, sp - 8, 8, false⟩, ⟨.store, sp - 32, 8, false⟩, ⟨.store, sp - 36, 4, false⟩,
    ⟨.load, sp - 36, 4, false⟩, ⟨.store, sp - 12, 4, false⟩, ⟨.load, sp - 12, 4, false⟩,
    ⟨.load, sp - 32, 8, false⟩, ⟨.store, buf, 4, false⟩, ⟨.load, sp - 8, 8, false⟩,
    ⟨.load, sp, 8, false⟩]

/-- `sqlite3_setlk_timeout`: save RBP, spill RDI, ESI and EDX, compare the
spilled ESI with -1, restore RBP and return. Both branches make these accesses. -/
def timeoutAccesses (sp : Nat) : List Event :=
  [⟨.store, sp - 8, 8, false⟩, ⟨.store, sp - 16, 8, false⟩, ⟨.store, sp - 20, 4, false⟩,
    ⟨.store, sp - 24, 4, false⟩, ⟨.load, sp - 20, 4, false⟩, ⟨.load, sp - 8, 8, false⟩,
    ⟨.load, sp, 8, false⟩]

/-- RAX holds RDI and RDX the byte-swapped ESI after the store recipe. -/
def putCore (m : MState) (exit : Word) : State :=
  { ((m.core.write .rax (m.core.read .rdi)).write .rdx (swappedArgument m)).write .rsp
      (m.core.read .rsp + 8#64) with rip := exit }

/-- SQLite's result with SETLK_TIMEOUT and API_ARMOR disabled: 25
(`SQLITE_RANGE`) when the timeout is below -1 as a signed 32-bit value, else 0. -/
def timeoutResult (m : MState) : Word :=
  if ((m.core.read .rsi).setWidth 32).slt 0xffffffff#32 then 25#64 else 0#64

/-- The flags of the CMP against -1, the result in RAX, and the return. -/
def timeoutCore (m : MState) (exit : Word) : State :=
  { (m.core.write .rax (timeoutResult m)).write .rsp (m.core.read .rsp + 8#64) with
    rip := exit,
    flags := Ext.AluOp.flagsN .cmp ((m.core.read .rsi).setWidth 32) 0xffffffff#32 }

/-- `get4` returns the big-endian value of the four bytes at RDI. `put4`
writes ESI big-endian to the four bytes at RDI. `setlkTimeout` returns
`timeoutResult`. RBP is restored, RET pops the caller's slot, and memory changes
only in the frame and, for `put4`, the destination. A read buffer is apart from
the frame. A written buffer is apart from the frame, the return slot and the
body. -/
def Effect (rule : Rule) (entry : Word) (m : MState) (exit : Word) : Prop :=
  let sp := (m.core.read .rsp).toNat
  let buf := (m.core.read .rdi).toNat
  match rule with
  | .get4 =>
    ∀ a b c d : Byte, m.memory.readBytes buf 4 = some [a, b, c, d] →
      Disjoint buf 4 (sp - 32) 32 →
      ∃ after : Memory,
        ReturnsWithAccesses exit m
          ⟨returnCore m exit .rax ((packBE a b c d).setWidth 64), after⟩ (get4Accesses sp buf) ∧
        Memory.WritesWithin m.memory after (InFrame .get4 m)
  | .put4 =>
    m.memory.Permitted .write buf 4 →
    Disjoint buf 4 (sp - 36) 44 →
    Disjoint buf 4 entry.toNat Rule.put4.bytes.length →
      ∃ after : Memory,
        ReturnsWithAccesses exit m ⟨putCore m exit, after⟩ (put4Accesses sp buf) ∧
        Memory.WritesWithin m.memory after
          (fun address => InFrame .put4 m address ∨ (buf ≤ address ∧ address < buf + 4)) ∧
        ∀ index < 4, after.bytes.get? (buf + index) =
          (unpackBE ((m.core.read .rsi).setWidth 32))[index]?
  | .setlkTimeout =>
    ∃ after : Memory,
      ReturnsWithAccesses exit m ⟨timeoutCore m exit, after⟩ (timeoutAccesses sp) ∧
      Memory.WritesWithin m.memory after (InFrame .setlkTimeout m)

/-- The execution theorem takes the loaded body, the ABI entry state and the
frame premises. -/
def Correct (rule : Rule) (entry : Word) : Prop :=
  ∀ (m : MState) (exit : Word), Ext.Loaded m.memory entry rule.bytes → Entry m entry exit →
    FrameReady rule m entry → Effect rule entry m exit

end Silmaril.X86.FramedLeaf.Spill
