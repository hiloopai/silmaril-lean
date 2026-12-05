module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Image.Defs
public import Silmaril.Formats.Sqlite.Vdbe.Defs
public import Silmaril.Process.Mt.MaurerPGA.Defs
public import Silmaril.Process.Mt.X86.Defs

/-! The production bytecode and the post-relocation process entry for a scalar
integer query on a fresh, exclusively used in-memory connection. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteSelectConst

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.X86 (Byte Word)

/-- Physical opcode order in the pinned build. Init visits slot 4 before slot 1. -/
def selectConstProgram5 (k : Int32) : Silmaril.Formats.Sqlite.Vdbe.Program :=
  #[.init 4, .integer k 1, .resultRow 1 1, .halt 0, .goto 1]

/-- The scalar program with the initial unconditional jump composed into Init. -/
def selectConstProgram4 (k : Int32) : Silmaril.Formats.Sqlite.Vdbe.Program :=
  #[.init 1, .integer k 1, .resultRow 1 1, .halt 0]

def selectOneProgram : Silmaril.Formats.Sqlite.Vdbe.Program := selectConstProgram5 1

/-- Phases of the client protocol. Each call starts at the public entry PC. -/
inductive Call where
  | stepRow | columnInt0 | stepDone
  deriving DecidableEq

def Call.entry : Call → Word
  | .stepRow | .stepDone => 0xbec50
  | .columnInt0 => 0x20630

def Call.nullPCs : Call → List Word
  | .stepRow => Image.stepRowPCs
  | .columnInt0 => Image.columnIntPCs
  | .stepDone => Image.stepDonePCs

/-- The projection of SQLite's ordinary retirements and the two ABI primitive
entries. The latter denote the resolved libc symbols in a separate image. -/
def Call.pcs (call : Call) (fullMutex : Bool) (lock unlock : Word) : List Word :=
  if fullMutex then call.nullPCs.flatMap fun pc =>
    if pc = 0xff60 then [0xff55, 0x15590, 0xfae0, lock]
    else if pc = 0xff80 then [0xff75, 0x15560, 0xf5c0, unlock]
    else [pc]
  else call.nullPCs

inductive Handle where
  | config | db | stmt | ops | mem | btree | shared | pager
  deriving DecidableEq

def size : Handle → Nat
  | .config => 440
  | .db => 800
  | .stmt => 312
  | .ops => 5 * 24
  | .mem => 2 * 56
  | .btree => 0x12
  | .shared => 8
  | .pager => 0x130

abbrev Layout := MaurerPGA.Placement size
abbrev Span := MaurerPGA.Span size
abbrev Action := MaurerPGA.Action size Unit

def dbErrCode : Span := ⟨.db, 0x50, 4, by decide, by decide⟩
def dbActive : Span := ⟨.db, 0xd8, 4, by decide, by decide⟩
def stmtCacheCtr : Span := ⟨.stmt, 0x2c, 4, by decide, by decide⟩
def stmtPC : Span := ⟨.stmt, 0x30, 4, by decide, by decide⟩
def stmtErrorAction : Span := ⟨.stmt, 0xc4, 1, by decide, by decide⟩
def stmtState : Span := ⟨.stmt, 0xc7, 1, by decide, by decide⟩
def stmtResultRow : Span := ⟨.stmt, 0xa0, 8, by decide, by decide⟩
def stmtVmStep : Span := ⟨.stmt, 0xe4, 4, by decide, by decide⟩
def stmtRun : Span := ⟨.stmt, 0xec, 4, by decide, by decide⟩
def opInitCounter : Span := ⟨.ops, 4, 4, by decide, by decide⟩
def opInteger : Span := ⟨.ops, 24 + 4, 4, by decide, by decide⟩
def reg1Value : Span := ⟨.mem, 56, 8, by decide, by decide⟩
def reg1Flags : Span := ⟨.mem, 56 + 0x14, 2, by decide, by decide⟩

def put (span : Span) (value : Word) : Action := .local (.store span (fun _ => value))

def observe (span : Span) : Action := .local (.load 0 span (fun _ => true))

def returnWord (f : Word → Word) : Action :=
  .local (.regs (fun regs r => if r = 0 then f (regs 0) else regs r) (fun _ => true))

def stepRow (p : Layout) : List Action :=
  [observe opInteger, .local (.store reg1Value (fun r => ((r 0).setWidth 32).signExtend 64)),
   put reg1Flags 4, put opInitCounter 1, put stmtCacheCtr 3, put stmtPC 3,
   put stmtResultRow (BitVec.ofNat 64 (p.base .mem + 56)), put stmtState 2,
   put stmtVmStep 4, put stmtRun 1, put dbActive 1, put dbErrCode 100, returnWord (fun _ => 100)]

def columnInt0 : List Action :=
  [observe reg1Value, returnWord (fun v => (v.setWidth 32).setWidth 64)]

def stepDone : List Action :=
  [put stmtResultRow 0, put stmtErrorAction 0, put stmtState 3,
   put stmtVmStep 5, put dbActive 0, put dbErrCode 101, returnWord (fun _ => 101)]

def Call.actions (p : Layout) : Call → List Action
  | .stepRow => SqliteSelectConst.stepRow p
  | .columnInt0 => SqliteSelectConst.columnInt0
  | .stepDone => SqliteSelectConst.stepDone

def Call.pga (p : Layout) (call : Call) : Silmaril.Semantics.PGA.Seq Action :=
  .finite ((call.actions p).map .basic)

/-- Read and write footprints of the abstract actions, in handle coordinates.
Same-value administrative stores of the x86 program can stutter at this layer. -/
def readFootprint (body : List Action) : Set (MaurerPGA.Addr size) :=
  { address | ∃ span dst test, .local (.load dst span test) ∈ body ∧ address ∈ span.footprint }

def writeFootprint (body : List Action) : Set (MaurerPGA.Addr size) :=
  { address | ∃ span value, .local (.store span value) ∈ body ∧ address ∈ span.footprint }

/-- The executable effects of the straight-line PGA body. -/
def runActions (p : Layout) : List Action → MaurerPGA.Registers → Memory →
    Option (MaurerPGA.Registers × Memory)
  | [], regs, memory => some (regs, memory)
  | .local action :: more, regs, memory => do
    let (regs', _, _, memory') ← (action.effect regs).run p regs memory
    runActions p more regs' memory'
  | _ :: _, _, _ => none

/-- A finite fragment at an instruction boundary of its extracted PGA thread. -/
noncomputable def atPga (p : Layout) (program : Silmaril.Semantics.PGA.Seq Action) (pc : Nat)
    (regs : MaurerPGA.Registers) : MaurerPGA.State size Unit :=
  ⟨p, regs, MaurerPGA.cursorEquiv (Silmaril.Semantics.PGA.extractAt program pc)⟩

abbrev VirtualConfig := MaurerPGA.State size Unit × Memory

def virtualStep (t : Nat) (before after : VirtualConfig) : Prop :=
  ∃ events, (MaurerPGA.isa size Unit).step t before.1 before.2 ()
    (.step after.1 (some events) after.2)

end Silmaril.Elf.Corpus.SqliteSelectConst
