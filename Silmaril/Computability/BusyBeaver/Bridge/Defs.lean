module

public import Silmaril.Computability.BusyBeaver.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Computability.TuringMachine.PostTuringMachine

@[expose] public section

namespace Silmaril.Computability.BusyBeaver

variable {Q Γ : Type} [Inhabited Γ]

/-- The configuration graph as a CSLib transition system. Each attempted instruction is an
edge, including the final edge to the terminal vertex `none`. -/
def Machine.configGraph (m : Machine Q Γ) : Cslib.LTS (Option (Config Q Γ)) Unit where
  Tr source _ target := match source with
    | some c => m.step c = target
    | none => False

/-- Mathlib's TM0 has separate write and move instructions. A move state remembers the
pending move and the state to read from after it. -/
inductive TM0State (Q : Type)
  | read (state : Q)
  | move (state : Q) (dir : Turing.Dir)
  deriving Inhabited

/-- The Mathlib TM0 machine which executes each successful instruction in two steps. -/
def Machine.toTM0 [Inhabited Q] (m : Machine Q Γ) : Turing.TM0.Machine Γ (TM0State Q)
  | .read state, symbol =>
    (m.transition state symbol).map fun i => (.move i.target i.move, .write i.write)
  | .move state dir, _ => some (.read state, .move dir)

/-- Embed a configuration at an instruction boundary, retaining the tape relative to the head.
Mathlib's TM0 has no absolute head index. -/
def Config.toTM0 (c : Config Q Γ) : Turing.TM0.Cfg Γ (TM0State Q) := ⟨.read c.state, c.tape⟩

end Silmaril.Computability.BusyBeaver
