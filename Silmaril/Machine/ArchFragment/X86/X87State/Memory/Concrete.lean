module

public import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Defs
public import Silmaril.X86.Features.Machine

/-! # Whole operands in permission-checked x86 process memory -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Process (Memory)
open Silmaril.X86 (Word)
open Silmaril.X86.Features (Result FeatureSet MState)
open Silmaril.X86.Features.Fpu
open MemInterface MemInterface.V2.X86 MemInterface.V2.X86.Bridge

/-- Interpret only the ordinary, tagless operand traffic of this fragment.
Barriers are inert in this sequential handler. -/
def processStep (mem : Memory) : (c : V2.Cmd x86Config) → V2.Reply x86Config c × Memory
  | .read n 0 req =>
    if (show X86AccessDescriptor from req.accessKind) == readAcc then
      match mem.readBytes req.address.toNat n with
      | some bs =>
        if h : bs.length = n then (.ok (bytesToReadResult bs h), mem) else (.error (), mem)
      | none => (.error (), mem)
    else (.error (), mem)
  | .write n 0 req data _ =>
    if (show X86AccessDescriptor from req.accessKind) == writeAcc then
      match mem.writeBytes req.address.toNat (dataToBytes n data) with
      | some next => (.ok (), next)
      | none => (.error (), mem)
    else (.error (), mem)
  | .read _ (_ + 1) _ => (.error (), mem)
  | .write _ (_ + 1) _ _ _ => (.error (), mem)
  | .barrier _ => ((), mem)

def process : V2.StepCat.StepModel x86Interface := ⟨Memory, processStep⟩

/-- Keep symbolic addressing until the actual CPU and decoded length are known. -/
inductive Decoded where
  | localOp (i : PureOp)
  | memory (i : MemOp) (operand : Silmaril.X86.Ext.Mem)

def Decoded.instr : Decoded → Instr
  | .localOp i => i.instr
  | .memory i m => i.instr m

def Decoded.resolve (i : Decoded) (cpu : Silmaril.X86.Features.State) (len : Nat) : Op :=
  match i with
  | .localOp p => .localOp p
  | .memory op m => .memory op (m.addr cpu.core (cpu.rip + BitVec.ofNat 64 len))

def Decoded.tree (i : Decoded) (cpu : Silmaril.X86.Features.State) (len : Nat) : Tree :=
  (i.resolve cpu len).free (project cpu.x87) .whole

/-- The initial memory comes from the handler. Keep the ordered replies, including aborts. -/
def Decoded.run (i : Decoded) (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Memory) :
    Result × List (Logged.Exchange x86Interface) :=
  let (o, m, log) := Supported.run (Logged.instrument process) (i.tree cpu len) (mem, [])
  (commit cpu len m o, log)

/-- The feature test precedes every operand request and pending-exception test. -/
def Decoded.step (i : Decoded) (F : FeatureSet) (len : Nat) (m : MState) :
    Silmaril.X86.Features.Outcome × List (Logged.Exchange x86Interface) :=
  if F.has .x87 then
    let (r, log) := i.run m.state len m.memory
    match r with
    | .retired s mem => (.retired ⟨s, mem⟩, log)
    | .fault f => (.fault f, log)
    | .unmodeled => (.unmodeled, log)
  else (.featureUD .x87, [])

end Silmaril.Machine.ArchFragment.X87State
