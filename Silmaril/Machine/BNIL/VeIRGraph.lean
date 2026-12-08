module

public import Silmaril.Machine.BNIL.VeIRBlock

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

/-- Allocate the arena once. Its pointer dominates every compiled block. -/
def arenaEntry (size : Nat) (start : String) : VeIRCore.Block :=
  ⟨"entry", [], (allocCode size).toArray, .br ⟨start, []⟩⟩

def emitGraph (size : Nat) (start : String) (g : Graph) : Array VeIRCore.Block :=
  (arenaEntry size start :: g.map fun (label, exit) => emitBlock label exit).toArray

/-- Use the interpreter's block map and the global SSA name check before
    accepting the module shared by the interpreter and printer. -/
def assemble (size returns : Nat) (start : String) (g : Graph) : Except String VeIRModule := do
  let blocks := emitGraph size start g
  let _ ← buildBlockMap blocks
  let _ ← checkDefinitions blocks
  return ⟨blocks, returns⟩

end Silmaril.Machine.BNIL.VeIR.Plan
