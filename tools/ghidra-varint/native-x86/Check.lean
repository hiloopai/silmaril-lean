module

import Silmaril.Machine.X86.SqliteVarint.Defs
meta import Silmaril.Machine.X86.SqliteVarint.Defs
import Silmaril.Machine.Ghidra.Varint.Codec.Defs
meta import Silmaril.Machine.Ghidra.Varint.Codec.Defs
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Defs
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.Defs

open Silmaril Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra

def core (pc sp di si : Word) : X86.State :=
  { rip := pc
    regs := fun r => match r with
      | .rdi => di | .rsi => si | .rsp => sp | _ => 0
    flags := ⟨none, none, none, none, none, none⟩ }

def lengthRAM := stack 0x1234

def edges : List UInt64 :=
  [0, 1, (UInt64.size - 1).toUInt64] ++ (List.range 9).flatMap fun i =>
    let x := (128 ^ (i + 1) : Nat).toUInt64
    [x - 1, x, x + 1]

def checkMarks (fs : List Frame) (marks : List MarkSpan) : IO Unit := do
  for f in fs do
    unless marks.contains ⟨f.before.core.rip.toNat, f.size⟩ do
      throw (IO.userError s!"unmarked instruction at {f.before.core.rip.toNat}")

def testLength : IO Unit := do
  for x in edges do
    let s := core 0 8 x.toBitVec 0
    let some (fs, t) := run lengthImage 0x1234 32 ⟨s, lengthRAM⟩
      | throw (IO.userError s!"native length {x} failed")
    checkMarks fs (Fixture.vexLengthBlocks.flatMap extractBlockMarks)
    let y := eax t.core
    let some (g, gm) := (Varint.runLength x lengthRAM).toOption
      | throw (IO.userError "p-code length failed")
    let some (v, vm) := (Vex.runLength Fixture.vexLengthBlocks 12 x lengthRAM).toOption
      | throw (IO.userError "VEX length failed")
    for mem in [gm, vm, t.memory] do
      unless mem.regions == lengthRAM.regions && mem.bytes.size == 8 &&
          mem.readBytes 8 8 == lengthRAM.readBytes 8 8 do
        throw (IO.userError s!"length RAM mismatch {x}")
    unless accesses fs == [⟨.load, 8, 8, false⟩] &&
        t.core.flags.overflow.isNone && t.core.flags.adjust.isNone &&
        t.core.flags.zero == some true do
      throw (IO.userError s!"unexpected native length effects {x}")
    unless y == g && y == v && t.core.read .rsp == 16 && t.core.rip == 0x1234 do
      throw (IO.userError s!"length mismatch {x}")
    IO.println s!"length {x} = {y} ({fs.length} instructions)"
    if x == 0 || x == 128 || x == 2^63 then
      IO.println s!"native PCs {fs.map (·.before.core.rip.toNat)}"

def coverage (image : List Byte) (size : Nat) (spans : List (Nat × Nat))
    (blocks : List Vex.Raw.Block) (gaps : List Nat) : IO Unit := do
  unless image.length == size do throw (IO.userError "wrong image size")
  let mut endPC := 0
  let mut missing := []
  for (pc, len) in spans do
    unless pc == endPC do throw (IO.userError "noncontiguous p-code")
    endPC := pc + len
    match instruction image (BitVec.ofNat 64 pc) with
    | some (_, n) =>
      unless n == len do throw (IO.userError s!"length mismatch at {pc}")
    | none =>
      missing := missing ++ [pc]
      let some (_, n) := Ext8.decode ((image.drop pc).take maxInstrLength)
        | throw (IO.userError s!"unsupported even by Ext8 at {pc}")
      unless n == len do throw (IO.userError s!"Ext8 mismatch at {pc}")
  unless endPC == size && missing == gaps do throw (IO.userError "unexpected coverage")
  let marks := (blocks.flatMap extractBlockMarks).eraseDups
  for m in marks do
    unless spans.contains (m.pc, m.len) && !missing.contains m.pc do
      throw (IO.userError s!"unsupported VEX mark at {m.pc}")
  IO.println s!"{size} bytes, {spans.length} p-code spans, {marks.length} distinct VEX marks, Ext gaps {missing}"

def layout : Codec.Layout := ⟨16, 32, 72⟩

/-- Holes remain unbacked until written. Keep a canary and a prior event. -/
def seed (a b : Option UInt8) : Codec.State := Id.run do
  let mut xs := Array.replicate 80 none
  for i in [72:80] do xs := xs.set! i (some (if i == 73 then 16 else 0))
  xs := ((xs.set! 16 a).set! 17 b).set! 24 (some 0xab)
  return { bytes := xs, events := #[⟨.store, .buffer, 24, 1, 0xab⟩] }

def ram (s : Codec.State) : Process.Memory := Id.run do
  let mut bytes : Process.ByteMemory := {}
  for i in [:s.bytes.size] do
    if let some b := s.bytes[i]! then bytes := bytes.insert i b.toBitVec
  return ⟨[⟨0, s.bytes.size, ⟨true, true, false⟩⟩], bytes⟩

/-- Use the model's access descriptors, with values from pre-load/post-store RAM.
Check the RET read and omit only that event. Do not infer stores from a diff. -/
def project (fs : List Frame) (t : MState) (s : Codec.State) : Option Codec.State := do
  guard (t.core.rip == 4096 && t.core.read .rsp == 80)
  let mut events := s.events
  for f in fs do
    let es := MemEvent.extAccesses f.instr f.before.core f.size
    if f.instr == .ret then
      guard (es == [⟨.load, 72, 8, false⟩])
    else
      for e in es do
        guard (!e.locked && e.size ≤ 8)
        let (kind, mem) ← match e.kind with
          | .load => some (Codec.Kind.load, f.before.memory)
          | .store => some (Codec.Kind.store, f.after.memory)
          | _ => none
        let tag ← (Codec.region layout s kind e.addr e.size).toOption
        let v ← Ext.loadN mem (BitVec.ofNat 64 e.addr) e.size
        events := events.push ⟨kind, tag, e.addr, e.size, v.toNat⟩
  guard (s.base == 0 && t.memory.regions == [⟨0, s.bytes.size, ⟨true, true, false⟩⟩])
  let bytes := (Array.range s.bytes.size).map fun i =>
    (t.memory.bytes.get? i).map fun b => b.toNat.toUInt8
  return { s with bytes, events }

def shortMarks := (Fixture.vexCodecShortBlocks.flatMap extractBlockMarks).filter (·.pc != 207)

def testCodec (entry : Codec.Entry) (x : UInt64) (s : Codec.State) (showPath : Bool) : IO Unit := do
  let regs := core (BitVec.ofNat 64 entry.pc) 72 16 (if entry == .get then 32 else x.toBitVec)
  let some (fs, t) := run codecImage 4096 16 ⟨regs, ram s⟩
    | throw (IO.userError s!"native codec failed at entry {entry.pc}")
  checkMarks fs shortMarks
  let some caller := project fs t s | throw (IO.userError "invalid access or pop")
  let n := if entry == .get then (t.core.read .rax).toNat.toUInt8.toUInt64 else eax t.core
  let expected := some (n, caller)
  unless (Codec.invoke Codec.code entry layout x s).toOption == expected &&
      (Vex.invokeCodec Fixture.vexCodecShortBlocks entry layout x s 4).toOption == expected do
    throw (IO.userError s!"codec mismatch at entry {entry.pc}, input {x}, {repr s}")
  if showPath then
    IO.println s!"native PCs {fs.map (·.before.core.rip.toNat)}, count {n}"
    IO.println s!"events {repr (caller.events.toList.drop s.events.size)}"

/-- Mutate only the native image. The IR fixtures remain unchanged. -/
def controls : IO Unit := do
  let initial := MState.mk (core 0 8 64 0) lengthRAM
  let evaluate := fun image => (run image 0x1234 32 initial).map fun (_, t) => eax t.core
  unless evaluate lengthImage == some 1 && evaluate (lengthImage.set 3 6) == some 2 &&
      (Varint.runLength 64 ()).toOption == some (1, ()) &&
      (Vex.runLength Fixture.vexLengthBlocks 12 64 ()).toOption == some (1, ()) do
    throw (IO.userError "shift mutation did not separate native from both IRs")
  -- P-code keeps incoming OF on this path. The native shift makes it undefined.
  for oflag in [0, 1] do
    let some r := (Varint.execute Varint.code 32 0 { rdi := 64, of_ := oflag }).toOption
      | throw (IO.userError "p-code flag control failed")
    unless r.of_ == oflag && r.rax == 1 do throw (IO.userError "unexpected p-code flags")
  let jo := lengthImage.set 9 0x70
  unless instruction jo 9 == some (.jcc8 .o 21, 2) && (evaluate jo).isNone do
    throw (IO.userError "branch on undefined OF")
  let bad := lengthImage.set 0 0x62
  unless (instruction bad 0).isNone && (evaluate bad).isNone &&
      (evaluate (lengthImage.take 32)).isNone &&
      (run lengthImage 0x1234 3 initial).isNone &&
      (run lengthImage 0x1235 32 initial).isNone &&
      (run lengthImage 0x1234 32 ⟨initial.core, ⟨lengthRAM.regions, {}⟩⟩).isNone do
    throw (IO.userError "invalid length invocation succeeded")
  let missing := ram (seed (some 128) none)
  let ro := { missing with regions := [⟨0, 80, ⟨true, false, false⟩⟩] }
  unless (run codecImage 4096 16 ⟨core 272 72 16 32, missing⟩).isNone &&
      (run codecImage 4096 16 ⟨core 192 72 16 1, ro⟩).isNone do
    throw (IO.userError "invalid codec access succeeded")
  -- Storing an already-present value must still produce a store event.
  testCodec .put 128 (seed (some 129) (some 0)) false
  IO.println "Mutation, undefined branch, decode, fuel, pop and RAM controls passed"

public def main : IO Unit := do
  unless (Codec.decode Codec.code).toOption.isSome do throw (IO.userError "invalid codec lift")
  coverage lengthImage 33 (Varint.code.map fun i => (i.pc, i.size)) Fixture.vexLengthBlocks []
  coverage codecImage 784 (Codec.code.map fun i => (i.pc, i.size)) Fixture.vexCodecShortBlocks [59]
  testLength
  controls
  for x in [:16384] do
    testCodec .put x.toUInt64 (seed none none) (x == 0 || x == 128)
    if x < 128 then testCodec .get 0 (seed (some x.toUInt8) none) (x == 0)
    testCodec .get 0 (seed (some (128 + x / 128).toUInt8) (some (x % 128).toUInt8)) (x == 0)
  IO.println "Three-way agreement on 16384 put, 128 one-byte get, 16384 two-byte get"
