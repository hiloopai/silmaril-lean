module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Thms

/-! # Finite observations of the Sail memory models on LambdaSSA blocks -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockModels

open Silmaril.X86.MemoryModel.Tso BlockBridge
open RaceLadder (Model)
open RaceUB (Policy)

/-- All thread returns, the global reply-bearing word and final partial heap. -/
structure Outcome (T : Type) where
  events : List (XEvent T)
  values : T → Val
  heap : Mem

variable {T : Type} [DecidableEq T]

/-- Only completing controls. TSO starts and ends with all FIFOs empty. -/
def base (b : Model) (q : T → Cursor) (m : Mem) : Set (Outcome T) :=
  {o | ∃ q', RaceLadder.Runs b program q q' m o.events o.heap ∧ finished q' o.values}

/-- Completion filters the observation. Fault reachability still uses all
prefixes of the original program, with no completion or drainage filter. -/
def checked (b : Model) (p : Policy) (q : T → Cursor) (m : Mem) : Set (Outcome T) :=
  {o | ∃ q', RaceLadder.Checked b p program q q' m o.events o.heap ∧ finished q' o.values}

/-- Memory feasibility on the whole word, independently of the SSA terms. -/
def feasible (b : Model) (m : Mem) (o : Outcome T) : Prop :=
  match b with
  | .sc => Execution SCStep m o.events o.heap
  | .tso => Execution XWeakStep (xembed m) o.events (xembed o.heap)
  | .ra => ∃ s, Execution RA.Step (RA.initial m) o.events s ∧ RA.finalMem s = o.heap

def sbOutcome : Outcome Bool := ⟨SB.word, SB.zeros, SB.finalHeap⟩

end Silmaril.Machine.MemInterface.V2.Sail.BlockModels
