module

public import Silmaril.Calculi.ForspControl.Defs
public import Silmaril.SSA.LambdaRTL.StatefulSSA.Loop.Defs

/-! # From named λRTL to Forsp with a mutable register file -/

@[expose] public section
namespace Silmaril.Calculi.ForspControl.RTL

open Silmaril.SSA.LambdaRTL

variable {V K F α : Type}

/-- RTL reads registers from the world. There are no ambient SSA inputs. -/
def input : Isotope.LambdaSSA.Semantics.Env α := fun _ => .unit

/-- One operation of the RTL model or one register access per invocation. -/
def handler [DecidableEq V] (m : Model F Option α) :
    Forsp.ListHandler Name (Data α (StatefulSSA.Instr V F)) Prim (V → α) :=
  ForspControl.handler input (StatefulSSA.runInstr m)

variable [DecidableEq K]

/-- Named regions with nonrecursive joins. -/
def region (exit : K → Nat) (r : Region V K F) : Code α (StatefulSSA.Instr V F) :=
  ForspControl.region 0 (StatefulSSA.region exit r)

/-- Nested named regions with self-recursive labels. -/
def structured (exit : K → Nat) (r : Loop.Region V K F) : Code α (StatefulSSA.Instr V F) :=
  ForspControl.region 0 (StatefulSSA.structured exit r)

/-- Full-table jumps, including mutual recursion. First matching label wins. -/
def graph (exit : K → Nat) (g : CFG V K F) : Code α (StatefulSSA.Instr V F) :=
  ForspControl.region 0 (StatefulSSA.graph exit g)

end Silmaril.Calculi.ForspControl.RTL
