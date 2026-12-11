module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Boundary.Defs

/-! Saved prepared statements for the pinned NOMUTEX fixture. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.X86 (Word)
open Silmaril.Formats.Sqlite.Vdbe (Program)

/-- Slots 1 through 3 are shared with SELECT const. The initial jump goes to
a second block which yields first, then jumps back to slot 1 on re-entry. -/
def twoRows (a b : Int32) : Program :=
  #[.init 4, .integer b 1, .resultRow 1 1, .halt 0, .integer a 1, .resultRow 1 1, .goto 1]

def twoInitial (a b : Int32) : XCfg Unit :=
  let c := initial false b
  let m := Memory.install c.ms.bytes 0x201090 (le 4 7)
  let m := Memory.install m 0x202060 (List.replicate 72 0)
  let m := Memory.install m 0x202060 (le 1 72)
  let m := Memory.install m 0x202064 (le 4 (a.toBitVec.setWidth 64))
  let m := Memory.install m 0x202068 (le 4 1)
  let m := Memory.install m 0x202078 (le 1 85)
  let m := Memory.install m 0x20207c (le 4 1)
  let m := Memory.install m 0x202080 (le 4 1)
  let m := Memory.install m 0x202090 (le 1 9)
  let m := Memory.install m 0x202098 (le 4 1)
  { c with ms := ⟨regions, m⟩ }

/-- Splice at the indirect dispatch jumps in the existing PC certificates. -/
def firstPCs : List Word := Image.stepRowPCs.take 137 ++ Image.stepRowPCs.drop 161

def nextPCs : List Word := Image.stepDonePCs.take 91 ++ Image.stepRowPCs.drop 137

def invoke (pcs : List Word) (c : XCfg Unit) : Option (XCfg Unit) :=
  replay (environment false) pcs (enter .stepRow c)

/-- Keep the fixed image, configuration, return slot and shared opcode block.
Exclude scratch, row-call stores, nOp and slots 4 through 6. -/
def fixed (addr : Nat) : Bool :=
  addr < 0x200000 ||
    (Call.stepRow.outside addr && !(0x201090 ≤ addr && addr < 0x201094) &&
      !(0x202060 ≤ addr && addr < 0x2020a8))

def frame (bytes : ByteMemory) : ByteMemory :=
  bytes.filter fun addr _ => fixed addr

abbrev Field := Nat × List Byte

/-- Expected mutable storage at SQLITE_ROW. Only the first of two rows
needs the Goto in slot 6. The VM step counter is a separate input. -/
def fields (more : Bool) (k : Int32) (steps : Word) : List Field :=
  [(0x200050, le 4 100), (0x2000d8, le 4 1), (0x2000e4, le 4 0),
   (0x200198, le 4 0), (0x200298, le 4 0), (0x201030, le 4 (if more then 6 else 3)),
   (0x201034, le 4 0), (0x201048, le 8 0), (0x2010a0, le 8 0x203038),
   (0x2010c7, le 1 2), (0x2010e4, le 4 steps), (0x2010ec, le 4 1),
   (0x203038, le 8 k.toInt64.toBitVec), (0x20304c, le 2 4)] ++
    if more then [(0x20102c, le 4 3), (0x202090, le 1 9), (0x202098, le 4 1)] else []

def hasFields (bytes : ByteMemory) (fs : List Field) : Prop :=
  fs.map (fun f => Memory.readBacking bytes f.1 f.2.length) = fs.map (fun f => some f.2)

/-- A predicate on the input alone. The caller replaces thread registers.
In particular this does not constrain the old native stack below the return slot. -/
def Saved (b : Int32) (more : Bool) (k : Int32) (steps : Word) (c : XCfg Unit) : Prop :=
  c.status = none ∧ c.ms.regions = regions ∧
    frame c.ms.bytes = frame (initialBytes false b) ∧ hasFields c.ms.bytes (fields more k steps)

def yielded (more : Bool) (k : Int32) : Observation :=
  { Observation.expected k 100 2 0x203038 with stmtPC := some (if more then 6 else 3) }

open Silmaril.Formats.Sqlite.Vdbe Silmaril.Formats.Sqlite.Vdbe.Boundary

/-- Thread 0 runs until the first return to the caller. No choice of
instruction list or prediction of the return code is an input. -/
def untilReturn : Nat → XCfg Unit → Option (XCfg Unit)
  | fuel, c => do
    let core ← getCore c
    if core.core.rip = callerReturn then return c
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let (next, tids) ← X86.exec1 (environment false) [0] c 0
      if tids == [0] then untilReturn fuel next else none

def outcome (o : Observation) : Option Event :=
  if o.result = some 100 ∧ o.rowAddress = some 0x203038 ∧ o.rowFlags = some 4 then
    o.rowValue.map fun v => .row [.integer (Int64.ofBitVec v)]
  else if o.result = some 101 then some (.halt 0)
  else none

def native (c : XCfg Unit) : Option (Event × XCfg Unit) := do
  let after ← untilReturn 294 (enter .stepRow c)
  let e ← outcome (observeCall after)
  return (e, after)

def intRow (k : Int32) : Event := .row [.integer k.toInt64]

/-- A label describes the remaining computation. Both entry paths reach
the same last-row contract. -/
inductive Phase where
  | ready | first | last | done

def program (a : Option Int32) (b : Int32) : Program :=
  match a with
  | none => selectConstProgram5 b
  | some k => twoRows k b

def entry (a : Option Int32) (b : Int32) : XCfg Unit :=
  match a with
  | none => initial false b
  | some k => twoInitial k b

def plan (a : Option Int32) (b : Int32) : Phase → Option (Event × Phase)
  | .ready => match a with
    | none => some (intRow b, .last)
    | some k => some (intRow k, .first)
  | .first => some (intRow b, .last)
  | .last => some (.halt 0, .done)
  | .done => none

def machineInv (a : Option Int32) (b : Int32) : Phase → XCfg Unit → Prop
  | .ready, c => c = entry a b
  | .first, c => ∃ k, a = some k ∧ observeCall c = yielded true k ∧ Saved b true k 3 c
  | .last, c => observeCall c = yielded false b ∧ ∃ n, Saved b false b n c
  | .done, c => observeCall c = Observation.expected b 101 3 0

def history (a : Option Int32) (b : Int32) : List (List Silmaril.Formats.Sqlite.Value) :=
  (a.toList ++ [b]).map fun k => [.integer k.toInt64]

def vdbeInv (a : Option Int32) (b : Int32) : Phase → State → Prop
  | .ready, s => s = State.initial
  | .first, s => ∃ k, a = some k ∧ s.pc = 6 ∧ s.halted = none ∧
      s.registers 1 = .integer k.toInt64 ∧ s.rows = [[.integer k.toInt64]]
  | .last, s => s.pc = 3 ∧ s.halted = none ∧ s.registers 1 = .integer b.toInt64 ∧ s.rows = history a b
  | .done, s => s.pc = 3 ∧ s.halted = some 0 ∧ s.registers 1 = .integer b.toInt64 ∧ s.rows = history a b

end Silmaril.Elf.Corpus.SqliteSelectConst.Resume
