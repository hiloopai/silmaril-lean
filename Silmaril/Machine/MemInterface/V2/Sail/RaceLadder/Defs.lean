module

public import Silmaril.Machine.BehSet.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs

/-!
# Race policies over the Sail V2 memory handlers

The model governs every reply before a fault. Only the observation of a
defined TSO run requires drainage. See the [guide](../RaceLadder.md).
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder

open Control V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action Policy)

inductive Model where
  | sc
  | tso
  | ra
  deriving DecidableEq, Repr

variable {T Q : Type} [DecidableEq T]

/-- The same instruction word, control endpoints and partial byte heaps for
the three existing handlers. No completion predicate is implicit. -/
def Runs (b : Model) (P : Program x86Interface T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T)) (u : Mem) : Prop :=
  match b with
  | .sc => Visible.Runs (P.run sc noEnv) (q, m) es (q', u)
  | .tso => Visible.Runs (P.run tso XFlush) (q, xembed m) es (q', xembed u)
  | .ra => RA.Runs P q q' m es u

/-- Reach the first racing offer. The control prefix and the memory execution
must agree on *all* preceding replies. Pending TSO stores are permitted here. -/
def Fault (b : Model) (p : Policy) (P : Program x86Interface T Q) (q : Q) (m : Mem) : Prop :=
  match b with
  | .sc => RaceUB.Fault P.schedule Action.mem p SCStep q m
  | .tso => RaceUB.Fault P.schedule Action.mem p XWeakStep q (xembed m)
  | .ra => RaceUB.Fault P.schedule Action.mem p RA.Step q (RA.initial m)

/-- A reachable fault makes every observation possible from this start.
The defined branch checks the *same* word that the Sail handler executes. -/
def Checked (b : Model) (p : Policy) (P : Program x86Interface T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T)) (u : Mem) : Prop :=
  Fault b p P q m ∨ (RaceUB.clean p [] (es.map Action.mem) = true ∧ Runs b P q q' m es u)

/-- Compare observations after a common completion test and projection.
The filter acts on outcomes, never on the prefixes that can trigger UB. -/
def outcomes {O : Type _} (m : Mem) (done : Q → Prop)
    (project : Q → List (XEvent T) → Mem → O)
    (R : Q → Mem → List (XEvent T) → Mem → Prop) : BehSet O :=
  {o | ∃ q' es u, R q' m es u ∧ done q' ∧ project q' es u = o}

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder
