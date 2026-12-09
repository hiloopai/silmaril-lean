module

public import Silmaril.Sim.MaurerISA.Fragment.Defs
public import Silmaril.X86.Ext.Machine

/-! Canonically encoded x86-64 instructions and the designated return address. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA.X64

open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext

def next : Outcome → Option MState
  | .retired s => some s
  | _ => none

/-- The decoded arm of `Ext.step`. Only classify the result of `Ext.exec`.
`isa.agrees` proves the classification agrees with the fetched machine. -/
def execute (exit : Word) (i : Instr) (s : MState) : Outcome :=
  match exec i s.core s.memory with
  | .ok core memory =>
    if i = .ret ∧ core.rip = exit then .returned ⟨core, memory⟩ else .retired ⟨core, memory⟩
  | .dataFault => .dataFault i
  | .divideError => .divideFault
  | .undefinedCondition c => .undefinedCondition c
  | .trap => .trapped

def isa (exit : Word) : Bridge Instr MState Outcome where
  next := next
  exec := execute exit
  tick := Silmaril.X86.Ext.step exit
  fetched i s := s.memory.fetchBytes s.core.rip.toNat i.length = some (encode i)
  agrees i _ h := step_of_fetch h (decode_encode i)

def base (i : Instr) : Bool := (toInstr? i).isSome

def start (m : Silmaril.Process.Memory) (s : Silmaril.X86.State) : Memory MState Outcome :=
  store (.live ⟨s, m⟩)

end Silmaril.Sim.MaurerISA.X64
