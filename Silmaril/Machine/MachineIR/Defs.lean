module

public import Silmaril.Machine.MachineIR.Scope
public import Silmaril.Machine.MachineIR.Operands
public import Silmaril.X86.Str9D.Defs
public import Silmaril.X86.Features.Ext.BaseInt.Encoding
public import Silmaril.X86.Features.Ext.BaseInt.Semantics
public import Silmaril.X86.Str9FsXN.Defs
public import Silmaril.X86.Features.Ext.Sse2.Encoding
public import Silmaril.X86.Features.Ext.Sse2.Semantics
public import Silmaril.X86.Features.Ext.SsePacked.Semantics

/-!
# Machine operations for SQLite on SysV AMD64

This is new Silmaril work using **Neel Krishnaswami’s** [SSA calculi](../../../docs/projects/compilers/ssa-v2/README.md)
from *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.

This sequential dialect threads one typed state through SSA. Integer instructions
lower to scoped BIR expressions when possible. Residual primitives execute
the indicated Silmaril x86 semantics. See `tools/sqlite-machine-ir/README.md`.
-/

@[expose] public section
namespace Silmaril.Machine.MachineIR
open Silmaril.Process (Memory)
open Silmaril.X86

/-- All registers observable by the legacy integer and SSE profile, with
the byte-addressed permission-checked address space. DF is assumed clear. -/
structure State where
  cpu : Silmaril.X86.Float.State
  memory : Memory

def State.legacy (s : State) : Sse9.XState := ⟨⟨s.cpu.core, s.memory⟩, s.cpu.xmm⟩

def State.wide (s : State) : Features.State :=
  (Features.State.ofCore s.cpu.core).withFloat s.cpu

/-- Architectural faults, choices requiring extra information, and model
limits are distinct. None of these grant an arbitrary continuation. -/
inductive Stop where
  | memory | alignment | divide | trap
  | flag (condition : Ext.Cond)
  | scalar (fault : Silmaril.X86.Float.Fault)
  | packed (fault : Features.Fault)
  | outsideModel
  deriving DecidableEq, Repr

abbrev Result := Except Stop State

def State.integer (s : State) : Ext.Result → Result
  | .ok core mem => .ok ⟨{ s.cpu with core }, mem⟩
  | .dataFault => .error .memory
  | .divideError => .error .divide
  | .undefinedCondition c => .error (.flag c)
  | .trap => .error .trap

def State.summary (s : State) : Bir9.XResult → Result
  | .ok t mem => .ok ⟨{ s.cpu with core := t.core }, mem⟩
  | .dataFault => .error .memory
  | .divideError => .error .divide
  | .undefinedCondition c => .error (.flag c)
  | .trap => .error .trap

def ofPacked : Features.Result → Result
  | .retired cpu mem => .ok ⟨cpu.toFloat, mem⟩
  | .fault f => .error (.packed f)
  | .unmodeled => .error .outsideModel

/-- Typed operands come from the respective ISA grammars. -/
inductive Source where
  | int (i : Str9FsXN.Instr)
  | simd (i : Sse9.Instr)
  | scalar (i : Silmaril.X86.Float.Instr)
  | sse2 (i : Features.Sse2.Instr)
  | packed (i : Features.SsePacked.Instr)
  | baseInt (i : Features.BaseInt.Instr)
  | stringOp (i : Str9D.Str)
  | relative (i : ScalarRead)
  | small (i : Small)
  deriving DecidableEq, Repr

/-- Listing decoders precede the canonical scalar and packed codecs. -/
def decode (bytes : List Byte) : Option (Source × Nat) := do
  if let some (i, n) := Str9FsXN.decode bytes then return (.int i, n)
  if let some (i, n) := Str9FsX.decodeSseL bytes then return (.simd i, n)
  if let some (i, n) := Silmaril.X86.Float.decode bytes then return (.scalar i, n)
  if let some (i, n) := Features.Sse2.decode bytes then return (.sse2 i, n)
  if let some (i, n) := Features.SsePacked.decode bytes then return (.packed i, n)
  if let some (i, n) := Features.BaseInt.decode bytes then return (.baseInt i, n)
  if let some (i, n) := Str9D.decodeStr bytes then return (.stringOp i, n)
  if let some (i, n) := ScalarRead.decode bytes then return (.relative i, n)
  if let some (i, n) := Small.decode bytes then return (.small i, n)
  none

def decodeExact (bytes : List Byte) : Option Source := do
  let (i, n) ← decode bytes
  guard (0 < n && n ≤ maxInstrLength && n == bytes.length)
  return i

def ofScalar : Silmaril.X86.Float.Result → Result
  | .commit t mem => .ok ⟨t, mem⟩
  | .fault f => .error (.scalar f)

def Source.exec (i : Source) (n : Nat) (s : State) : Result :=
  match i with
  | .int j => s.integer (Str9FsXN.exec j s.cpu.core s.memory n)
  | .simd j =>
    match Sse9.exec j s.cpu.core s.cpu.xmm s.memory (s.cpu.core.rip + BitVec.ofNat 64 n) with
    | .ok core xmm mem => .ok ⟨{ s.cpu with core, xmm }, mem⟩
    | .dataFault => .error .memory
    | .alignFault => .error .alignment
  | .scalar j => ofScalar (j.exec s.cpu s.memory)
  | .relative j => ofScalar (j.exec s.cpu s.memory)
  | .baseInt j =>
    match Features.BaseInt.execCore j n s.cpu.core s.memory with
    | .ok core mem => .ok ⟨{ s.cpu with core }, mem⟩
    | .dataFault => .error .memory
    | .unmodeled => .error .outsideModel
  | .stringOp j =>
    match Str9D.execStr false j s.cpu.core s.memory (s.cpu.core.rip + BitVec.ofNat 64 n) with
    | none => .error .memory
    | some (core, mem) => .ok ⟨{ s.cpu with core }, mem⟩
  | .small j => s.integer (j.exec s.cpu.core s.memory (s.cpu.core.rip + BitVec.ofNat 64 n))
  | .sse2 j => ofPacked (Features.Sse2.exec j n s.wide s.memory)
  | .packed j => ofPacked (j.exec n s.wide s.memory)

/-- One operation takes the old state and yields a fresh state or stops.
Only the integer BIR fragment has scalar SSA slots inside the operation. -/
inductive Op where
  | bir (b : Bir9.Block)
  | prim (i : Source) (n : Nat)
  deriving DecidableEq, Repr

def Op.eval (op : Op) (s : State) : Result :=
  match op with
  | .bir b => s.summary (b.run ⟨s.cpu.core, fun _ => 0⟩ s.memory)
  | .prim i n => i.exec n s

/-- The BIR lifter never sees unchecked extension entries (`x` or `sse`). -/
def listing : Ext9.Instr → Bir9X.XL
  | .ext8 (.base i) => .base (.ext i)
  | .ext8 (.new i) => .e8 i
  | .new i => .base (.n9 i)

/-- Exactly one source instruction per transfer, including branches and RET.
An unsupported symbolic form keeps its concrete typed executor. -/
def lower (i : Source) (n : Nat) : Op :=
  match i with
  | .int (.base (.base (.str9 (.ext9 j)))) =>
    match Bir9X.liftBlockX [(listing j, n)] with
    | some b => if Scope.block b then .bir b else .prim i n
    | none => .prim i n
  | _ => .prim i n

def compile (bytes : List Byte) : Option Op :=
  (decodeExact bytes).map fun i => lower i bytes.length

/-- Independently replay the decode, operand forms, byte length, symbolic
lifting and SSA scope against the entire supplied instruction slice. -/
def validate (bytes : List Byte) (op : Op) : Bool := decide (compile bytes = some op)

structure Row where
  bytes : List Byte
  op : Op
  deriving DecidableEq, Repr

/-- Address lookup may be sparse. A transfer out of the table is a refusal. -/
abbrev Code := Word → Option Row

inductive Refusal where
  | noEntry | fetch | undecoded | changed | invalid
  deriving DecidableEq, Repr

/-- Execution always checks current executable memory, including after stores.
Reconcile decoding the fetch window with decoding exactly the consumed slice. -/
def fetch (s : State) : Except Refusal (Source × List Byte) :=
  let pc := s.cpu.core.rip.toNat
  let window := fetchWindow s.memory maxInstrLength pc
  match decode window with
  | none => .error (if window.isEmpty then .fetch else .undecoded)
  | some (i, n) =>
    match s.memory.fetchBytes pc n with
    | none => .error .fetch
    | some bytes =>
      if decodeExact bytes = some i ∧ bytes.length = n then .ok (i, bytes)
      else .error .undecoded

/-- Direct execution independent of the code table and symbolic lifter. -/
def sourceStep (s : State) : Except Refusal Result :=
  (fetch s).map fun (i, bytes) => i.exec bytes.length s

def checkedWith (eval : Op → State → Result) (code : Code) (s : State) : Except Refusal Result :=
  match code s.cpu.core.rip with
  | none => .error .noEntry
  | some row =>
    match fetch s with
    | .error r => .error r
    | .ok (_, bytes) =>
      if row.bytes ≠ bytes then .error .changed
      else if validate bytes row.op then .ok (eval row.op s)
      else .error .invalid

def checkedStep (code : Code) (s : State) : Except Refusal Result :=
  checkedWith Op.eval code s

/-- Count retirements. Zero returns the current snapshot. A partial run
makes no assertion of termination, including for REP and backward edges. -/
def run (step : State → Except Refusal Result) : Nat → State → Except Refusal Result
  | 0, s => .ok (.ok s)
  | k + 1, s =>
    match step s with
    | .error reason => .error reason
    | .ok (.error fault) => .ok (.error fault)
    | .ok (.ok t) => run step k t

end Silmaril.Machine.MachineIR
