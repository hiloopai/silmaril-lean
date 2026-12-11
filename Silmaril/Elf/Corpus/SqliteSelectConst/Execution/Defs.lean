module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Defs

/-! The post-relocation single-threaded execution fixture. SQLite has load bias
zero. The two pthread entry addresses use a separate provider load bias; the
process supplies their standard recursive mutex contracts after the real PLT
jumps. The setup is a prepared-statement entry state. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env XCfg)
open Silmaril.X86 (Byte Reg Word)

def fixtureBase : Handle → Nat
  | .config => 0x10f5c0
  | .db => 0x200000
  | .stmt => 0x201000
  | .ops => 0x202000
  | .mem => 0x203000
  | .btree => 0x205000
  | .shared => 0x206000
  | .pager => 0x207000

def lockAddress : Word := 0x204000
def pthreadLock : Word := 0x595ba0
def pthreadUnlock : Word := 0x597570
def callerReturn : Word := 0x700000
def entryStack : Word := 0x410008

def fixtureLayout : Layout where
  base := fixtureBase
  bounded h := by cases h <;> decide
  disjoint h k neq := by cases h <;> cases k <;> first | exact (neq rfl).elim | decide

def environment (fullMutex : Bool) : Env Unit where
  prims := if fullMutex then [(pthreadLock, Prim.Std.recLock.id),
    (pthreadUnlock, Prim.Std.recUnlock.id)] else []

def regions : List Region :=
  [⟨0xf000, 0xd3cdd, ⟨true, false, true⟩⟩, ⟨0xe3000, 0x28a18, ⟨true, false, false⟩⟩,
   ⟨0x10c770, 0x6c30, ⟨true, true, false⟩⟩, ⟨0x200000, 0x8000, ⟨true, true, false⟩⟩,
   ⟨0x40f000, 0x1010, ⟨true, true, false⟩⟩]

/-- Install contiguous spans. Configuration and code are backed independently
from the GOT, which already holds its eager bindings at call entry. -/
def install (m : ByteMemory) (spans : List Image.Span) : ByteMemory :=
  spans.foldl (fun b s => Memory.install b s.address s.bytes) m

def initialBytes (fullMutex : Bool) (k : Int32) : ByteMemory :=
  let empty : ByteMemory := Std.ExtHashMap.emptyWithCapacity 4096
  let zeroes := [Handle.db, .stmt, .mem, .ops].map fun h : Handle =>
    ({ address := fixtureBase h, width := size h, contents := 0 } : Image.Span)
  let fixed := install empty (zeroes ++ Image.text ++ Image.dispatch ++ [
    -- PLT bindings and sqlite3Config.
    ⟨0x10f0b8, 8, 0x205c0⟩, ⟨0x10f320, 8, 0xff50⟩, ⟨0x10f2d8, 8, 0xff70⟩,
    ⟨0x10f640, 8, 0x15590⟩, ⟨0x10f650, 8, 0x15560⟩, ⟨0x10f768, 4, 0x7ffffffe⟩,
    ⟨0x10f558, 8, pthreadLock.toNat⟩, ⟨0x10f2c8, 8, pthreadUnlock.toNat⟩,
    -- The connection, its two backends, and the main database's WAL check.
    ⟨0x200018, 8, if fullMutex then lockAddress.toNat else 0⟩,
    ⟨0x200020, 8, 0x2002a0⟩, ⟨0x200028, 4, 2⟩, ⟨0x200058, 4, 0xff⟩,
    ⟨0x200064, 2, 0x0101⟩, ⟨0x200071, 1, 0x76⟩, ⟨0x2002a8, 8, 0x205000⟩,
    ⟨0x205008, 8, 0x206000⟩, ⟨0x205011, 1, 0⟩, ⟨0x206000, 8, 0x207000⟩,
    ⟨0x207128, 8, 0⟩,
    -- Vdbe in VDBE_READY_STATE; both Mem cells refer to the connection.
    ⟨0x201000, 8, 0x200000⟩, ⟨0x201024, 4, 2⟩, ⟨0x20102c, 4, 1⟩,
    ⟨0x201030, 4, 0xffffffff⟩, ⟨0x201068, 8, 0x203000⟩, ⟨0x201088, 8, 0x202000⟩,
    ⟨0x201090, 4, 5⟩, ⟨0x2010c0, 2, 1⟩, ⟨0x2010c4, 1, 2⟩, ⟨0x2010c6, 1, 0x80⟩,
    ⟨0x2010c7, 2, 0x4001⟩, ⟨0x203018, 8, 0x200000⟩, ⟨0x203050, 8, 0x200000⟩,
    -- Five Op records (24 bytes each).
    ⟨0x202000, 1, 8⟩, ⟨0x202008, 4, 4⟩,
    ⟨0x202018, 1, 72⟩, ⟨0x202020, 4, 1⟩,
    ⟨0x202030, 1, 85⟩, ⟨0x202034, 4, 1⟩, ⟨0x202038, 4, 1⟩,
    ⟨0x202048, 1, 71⟩, ⟨0x202060, 1, 9⟩, ⟨0x202068, 4, 1⟩,
    ⟨entryStack.toNat, 8, callerReturn.toNat⟩])
  Memory.install fixed 0x20201c (le 4 (k.toBitVec.setWidth 64))

def entryCore (call : Call) : Core :=
  ⟨{ regs := fun
        | .rsp => entryStack
        | .rdi => 0x201000
        | _ => 0
     rip := call.entry
     flags := ⟨none, none, none, none, none, none⟩ },
   fun _ => 0⟩

def thread (c : Core) (tid : Nat) : Option (TRec Core) :=
  if tid = 0 then some ⟨.run c, none⟩ else none

def initial (fullMutex : Bool) (k : Int32) : XCfg Unit :=
  ⟨thread (entryCore .stepRow), ⟨regions, initialBytes fullMutex k⟩, ⟨fun _ => none⟩, (), false, none⟩

def enter (call : Call) (c : XCfg Unit) : XCfg Unit :=
  { c with th := thread (entryCore call) }

def getCore (c : XCfg Unit) : Option Core := do
  let r ← c.th 0
  match r.st with
  | .run core => some core
  | _ => none

/-- Replay checks the actual PC before each scheduler step. In FULLMUTEX the
list includes both recursive primitive entry PCs for each call. -/
def replay (X : Env Unit) : List Word → XCfg Unit → Option (XCfg Unit)
  | [], c => some c
  | pc :: more, c => do
    let core ← getCore c
    if core.core.rip != pc then none else
      let (next, tids) ← X86.exec1 X [0] c 0
      if tids == [0] then replay X more next else none

def runCall (fullMutex : Bool) (call : Call) (c : XCfg Unit) : Option (XCfg Unit) :=
  replay (environment fullMutex) (call.pcs fullMutex pthreadLock pthreadUnlock) (enter call c)

/-- Three API calls with ordinary caller re-entry between returns. -/
def runQuery (fullMutex : Bool) (k : Int32) : Option (XCfg Unit × XCfg Unit × XCfg Unit) := do
  let row ← runCall fullMutex .stepRow (initial fullMutex k)
  let column ← runCall fullMutex .columnInt0 row
  let done ← runCall fullMutex .stepDone column
  return (row, column, done)

def valueAt (c : XCfg Unit) (address width : Nat) : Option Word :=
  (c.ms.readBytes address width).map (fun bs => BitVec.ofNat 64 (decLE bs))

def result (c : XCfg Unit) : Option Word := (getCore c).map (fun core => core.core.read .rax)

/-- ABI return, saved registers, and the row exposed by the prepared statement. -/
structure Observation where
  result : Option Word
  returnPC : Option Word
  stack : Option Word
  saved : Option (List Word)
  stmtPC : Option Word
  stmtState : Option Word
  rowAddress : Option Word
  rowValue : Option Word
  rowFlags : Option Word
  deriving DecidableEq

def observeCall (c : XCfg Unit) : Observation :=
  let core := getCore c
  ⟨result c, core.map (·.core.rip), core.map (·.core.read .rsp),
    core.map (fun s => [Reg.rbx, .rbp, .r12, .r13, .r14, .r15].map s.core.read),
    valueAt c 0x201030 4, valueAt c 0x2010c7 1, valueAt c 0x2010a0 8,
    valueAt c 0x203038 8, valueAt c 0x20304c 2⟩

def observeQuery (fullMutex : Bool) (k : Int32) : Option (Observation × Observation × Observation) :=
  (runQuery fullMutex k).map fun (row, column, done) =>
    (observeCall row, observeCall column, observeCall done)

def Observation.expected (k : Int32) (ret state rowAddress : Word) : Observation :=
  ⟨some ret, some callerReturn, some (entryStack + 8), some (List.replicate 6 0),
    some 3, some state, some rowAddress, some k.toInt64.toBitVec, some 4⟩

def expectedQuery (k : Int32) : Observation × Observation × Observation :=
  (Observation.expected k 100 2 0x203038,
   Observation.expected k (k.toBitVec.setWidth 64) 2 0x203038,
   Observation.expected k 101 3 0)

/-- Architectural store spans of the three calls, in addition to their
scratch stack. These include administrative stores that write back the same
value. The logical PGA footprints describe the abstract effects. -/
def Call.stores : Call → List (Nat × Nat)
  | .stepRow =>
      [(0x200050, 4), (0x2000d8, 4), (0x2000e4, 4), (0x200198, 4), (0x200298, 4),
       (0x20102c, 4), (0x201030, 4), (0x201034, 4), (0x201048, 8), (0x2010a0, 8),
       (0x2010c7, 1), (0x2010e4, 4), (0x2010ec, 4), (0x202004, 4), (0x203038, 8),
       (0x20304c, 2)]
  | .columnInt0 => [(0x201034, 4)]
  | .stepDone =>
      [(0x200050, 4), (0x2000d8, 4), (0x2000e4, 4), (0x200298, 4), (0x201034, 4),
       (0x201048, 8), (0x2010a0, 8), (0x2010c4, 1), (0x2010c7, 1), (0x2010e4, 4)]

def Call.outside (call : Call) (address : Nat) : Bool :=
  !(0x40f000 ≤ address && address < entryStack.toNat) &&
    !(call.stores.any fun (base, size) => base ≤ address && address < base + size)

def Call.frameBytes (call : Call) (memory : Memory) : ByteMemory :=
  memory.bytes.filter fun address _ => call.outside address

/-- SQLite-level observations shared with the PGA protocol. -/
structure SqliteObservation where
  code : Option Word
  pc : Option Word
  state : Option Word
  rowAddress : Option Word
  rowValue : Option Word
  rowFlags : Option Word
  deriving DecidableEq

def observeSqlite (memory : Memory) (ret : Option Word) : SqliteObservation :=
  let load (base width : Nat) :=
    (memory.readBytes base width).map fun bytes => BitVec.ofNat 64 (decLE bytes)
  ⟨ret, load 0x201030 4, load 0x2010c7 1, load 0x2010a0 8,
    load 0x203038 8, load 0x20304c 2⟩

def Observation.sqlite (o : Observation) : SqliteObservation :=
  ⟨o.result, o.stmtPC, o.stmtState, o.rowAddress, o.rowValue, o.rowFlags⟩

def runVirtual (memory : Memory) :
    Option ((MaurerPGA.Registers × Memory) × (MaurerPGA.Registers × Memory) ×
      (MaurerPGA.Registers × Memory)) := do
  let row ← runActions fixtureLayout (Call.stepRow.actions fixtureLayout) (fun _ => 0) memory
  let column ← runActions fixtureLayout (Call.columnInt0.actions fixtureLayout) row.1 row.2
  let done ← runActions fixtureLayout (Call.stepDone.actions fixtureLayout) column.1 column.2
  return (row, column, done)

def observeVirtual (memory : Memory) : Option (SqliteObservation × SqliteObservation × SqliteObservation) :=
  (runVirtual memory).map fun (row, column, done) =>
    (observeSqlite row.2 (some (row.1 0)), observeSqlite column.2 (some (column.1 0)),
      observeSqlite done.2 (some (done.1 0)))

def expectedSqlite (k : Int32) : SqliteObservation × SqliteObservation × SqliteObservation :=
  let (row, column, done) := expectedQuery k
  (row.sqlite, column.sqlite, done.sqlite)

/-- The hardware-level return observations attached to three SC call traces.
The ordinary client re-enters the public APIs between these boundaries. -/
def BinaryCompletes (fullMutex : Bool) (k : Int32) : Prop :=
  let env := environment fullMutex
  ∃ row column done,
    MtReach (X86.mtX env) sc Prim.table (Base.none Unit) (enter .stepRow (initial fullMutex k)) row ∧
    MtReach (X86.mtX env) sc Prim.table (Base.none Unit) (enter .columnInt0 row) column ∧
    MtReach (X86.mtX env) sc Prim.table (Base.none Unit) (enter .stepDone column) done ∧
    (observeCall row, observeCall column, observeCall done) = expectedQuery k

def VirtualCompletes (fullMutex : Bool) (k : Int32) : Prop :=
  let body (call : Call) := call.pga fixtureLayout
  let onCall (call : Call) (pc : Nat) (pair : MaurerPGA.Registers × Memory) : VirtualConfig :=
    (atPga fixtureLayout (body call) pc pair.1, pair.2)
  let endOf (call : Call) := onCall call (call.actions fixtureLayout).length
  ∃ row column done,
    Relation.ReflTransGen (virtualStep 0)
      (onCall .stepRow 0 (fun _ => 0, (initial fullMutex k).ms)) (endOf .stepRow row) ∧
    Relation.ReflTransGen (virtualStep 0) (onCall .columnInt0 0 row) (endOf .columnInt0 column) ∧
    Relation.ReflTransGen (virtualStep 0) (onCall .stepDone 0 column) (endOf .stepDone done) ∧
    (observeSqlite row.2 (some (row.1 0)), observeSqlite column.2 (some (column.1 0)),
      observeSqlite done.2 (some (done.1 0))) = expectedSqlite k

end Silmaril.Elf.Corpus.SqliteSelectConst
