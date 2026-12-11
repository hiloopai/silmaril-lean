module

public import Silmaril.Machine.Ghidra.Backends.Codec.Defs

/-! Two observations of SQLite's scratch-byte mask. The raw trace remains
available. The second observation retains the first two data events at the
mask and all data events of every other completed packet. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation

open Varint.Codec

/-- Exact bytes of the unprefixed mask in the 64-bit SQLite fixture. -/
def maskBytes : List UInt8 := [0x80, 0x64, 0x24, 0xf6, 0x7f]

def rawMask (pc : Nat) : Instr := ⟨pc, 5, ops59⟩

/-- A separate packet. The unique cell containing the saved result feeds
all three flag computations. No RAM load follows the store. -/
def savedMask (pc : Nat) : Instr := ⟨pc, 5, [
  .binary .INT_ADD (.u 0x4e80 8) (.k 8 0xfffffffffffffff6) .RSP,
  .unary .COPY .CF (.k 1 0),
  .unary .COPY .OF (.k 1 0),
  .LOAD_RAM (.u 0x6a00 1) (.u 0x4e80 8),
  .binary .INT_AND (.u 0x6a00 1) (.u 0x6a00 1) (.k 1 127),
  .STORE_RAM (.u 0x4e80 8) (.u 0x6a00 1),
  .binary .INT_SLESS .SF (.u 0x6a00 1) (.k 1 0),
  .binary .INT_EQUAL .ZF (.u 0x6a00 1) (.k 1 0),
  .binary .INT_AND (.u 0x2c280 1) (.u 0x6a00 1) (.k 1 255),
  .unary .POPCOUNT (.u 0x2c300 1) (.u 0x2c280 1),
  .binary .INT_AND (.u 0x2c380 1) (.u 0x2c300 1) (.k 1 1),
  .binary .INT_EQUAL .PF (.u 0x2c380 1) (.k 1 0)]⟩

/-- A syntactic guard for the same packet at another marker. Supplying bytes
and a lift is distinct from proving an ISA decoder or instruction fetch. -/
def replace? (bytes : List UInt8) (i : Instr) : Option Instr :=
  if bytes = maskBytes ∧ i = rawMask i.pc then some (savedMask i.pc) else none

def address (r : Regs) : Nat := (0xfffffffffffffff6 + r.rsp) % modulus 8

/-- Defined flags for a seven-bit result. Other modeled registers retain
their incoming values. AF is absent from the codec register file. -/
def flags (r : Regs) (v : Nat) : Regs :=
  { r with cf := 0, of_ := 0, sf := 0, zf := if v = 0 then 1 else 0,
           pf := if (BitVec.ofNat 8 v).cpop.toNat % 2 = 0 then 1 else 0 }

def maskEvents (extra : Bool) (tag : Tag) (addr byte : Nat) : Array Event :=
  let v := byte &&& 127
  let rd := Event.mk .load tag addr 1 v
  let pair := #[Event.mk .load tag addr 1 byte, Event.mk .store tag addr 1 v]
  if extra then pair ++ #[rd, rd, rd] else pair

/-- Both packets have this outcome. Only the event suffix depends on
`extra`. The first access checks bounds before initialization. -/
def maskOutcome (extra : Bool) (pc : Nat) (l : Layout) (r : Regs) (s : State) :
    Except Fault Flow := do
  let a := address r
  let tag ← region l s .load a 1
  let some b := s.bytes[a - s.base]?.join | throw (.uninitialized a)
  let v := b.toNat &&& 127
  return .next (pc + 5) (flags r v) { s with
    bytes := s.bytes.setIfInBounds (a - s.base) (some v.toUInt8)
    events := s.events ++ maskEvents extra tag a b.toNat }

/-- Comparison image only. The production decoder still admits only `code`. -/
def savedCode : List Instr :=
  code.map fun i => if i.pc = 59 then savedMask 59 else i

abbrev Snapshot := Regs × State

def withLog (t : Snapshot) (events : Array Event) : Snapshot :=
  (t.1, { t.2 with events })

/-- Read only the appended slice. At the distinguished packet remove exactly
events 2 through 4 of its five-event slice. Never search for an event value. -/
def keep (mask : Bool) (before : Nat) (events : Array Event) : Array Event :=
  let delta := events.extract before events.size
  if mask && delta.size == 5 then delta.extract 0 2 else delta

def update (mask : Bool) (before : Nat) (prefixLog : Array Event) (t : Snapshot) : Snapshot :=
  withLog t (prefixLog ++ keep mask before t.2.events)

/-- Process only completed IMARKs, preserving the caller's entire prefix.
The underlying raw run and its outcome are immutable. -/
def projectFrom (before : Nat) (prefixLog : Array Event) (result : Except Fault Snapshot) :
    List (Nat × Snapshot) → Run Fault Snapshot
  | [] => ⟨result.map (fun t => withLog t prefixLog), []⟩
  | (pc, t) :: rest =>
    let post := update (pc == 59) before prefixLog t
    let next := projectFrom t.2.events.size post.2.events result rest
    ⟨next.result, (pc, post) :: next.trace⟩

/-- The PC-based projection is scoped to the pinned raw image. -/
def projected (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat := budget) :
    Run Fault Snapshot :=
  let raw := source code entry l x s fuel
  projectFrom s.events.size s.events raw.result raw.trace

/-- Number of completed scratch mask packets in the raw trace. -/
def masks (trace : List (Nat × Snapshot)) : Nat :=
  trace.countP (fun row => row.1 == 59)

/-- Auxiliary view for comparing PCs, registers, byte images and first faults.
The ordered-event theorem uses `projected`, which retains much more information. -/
def frames (run : Run Fault Snapshot) : Run Fault Snapshot :=
  ⟨run.result.map (fun t => withLog t #[]),
    run.trace.map (fun row => (row.1, withLog row.2 #[]))⟩

end Silmaril.Machine.Ghidra.Backends.Codec.Observation
