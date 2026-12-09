module

public import Silmaril.Sim.MaurerISA.Fragment.Defs
public import Silmaril.Machine.RiscV.Ext.Machine.Defs

/-! The memory-backed RV64 model and its embedded base arithmetic fragment. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA.RV64

open Silmaril.RiscV.Ext

def next : Outcome → Option MState
  | .retired s => some s
  | _ => none

def isa : Bridge Instr MState Outcome where
  next := next
  exec := Instr.exec
  tick := MState.step
  fetched i s := s.core.pc.toNat % 4 = 0 ∧
    s.memory.fetchBytes s.core.pc.toNat 4 = some (encodeBytes i)
  agrees _ _ h := MState.step_of_fetchBytes h.1 h.2

def base : Instr → Bool
  | .compute (.base _) => true
  | _ => false

def start (m : Silmaril.Process.Memory) (s : Silmaril.RiscV.State) : Memory MState Outcome :=
  store (.live ⟨s, m⟩)

end Silmaril.Sim.MaurerISA.RV64
