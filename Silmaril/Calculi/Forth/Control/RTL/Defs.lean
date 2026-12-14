module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Defs

/-! # Compile named λRTL with its full register file as the Forth world -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.RTL

open Silmaril.SSA.LambdaRTL

variable {V K F α : Type}

/-- One primitive computes one model operation or accesses one register. -/
def handler [DecidableEq V] (m : Model F Option α) :
    Effects.Handler (Cell α) (Prim (StatefulSSA.Instr V F)) (V → α) :=
  Control.handler (fun _ => .unit) (StatefulSSA.runInstr m)

variable [DecidableEq K]

def named (exit : K → Nat) (r : Region V K F) : Program α (StatefulSSA.Instr V F) :=
  openCode (region (StatefulSSA.region exit r))

def graph (exit : K → Nat) (g : CFG V K F) : Program α (StatefulSSA.Instr V F) :=
  openCode (region (StatefulSSA.graph exit g))

end Silmaril.Calculi.Forth.Control.RTL
