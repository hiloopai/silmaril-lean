module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Defs

/-! # Finite observations at a common protocol schedule -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

/-- New TSO profile for Sail's one-shot lifecycle. Flushes may interleave
freely. A synchronization drains the issuer and any publishing thread. -/
def buffered (s : XState Nat) : Action Nat → XState Nat → Prop
  | .mem e, u => XWeakStep s e u
  | .sync t op, u => ∃ v, XFlushes s v ∧ v.buffer t = [] ∧
      (∀ i, (op.edge t).1 = .thread i → v.buffer i = []) ∧ XFlushes v u

/-- Include a byte's pending stores from its unique owner. At a drained
cut this function agrees with global memory. -/
def overlay (o : Rights) (s : XState Nat) : Mem := fun x =>
  match o x with
  | .thread t => viewMem s t x
  | .mutex _ => s.memory x

variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Fix the entire mixed word, both control endpoints and the final byte heap. -/
def Runs (b : RaceLadder.Model) (root : Nat) (q r : State X) (u : Mem)
    (es : List (Action Nat)) (v : Mem) : Prop :=
  match b with
  | .sc => Scheduled root q es r ∧ Execution Protocol.step u es v
  | .ra => Protocol.RARuns (program root) q r u es v
  | .tso => Scheduled root q es r ∧ Execution buffered (xembed u) es (xembed v)

/-- A reachable first racing offer overrides all observations. Its reply
is tentative and a TSO fault prefix need not have drained. -/
def Race (b : RaceLadder.Model) (p : Policy) (root : Nat) (q : State X) (u : Mem) : Prop :=
  match b with
  | .sc => Fault (Protocol.schedule (program root)) id p Protocol.step q u
  | .ra => Fault (Protocol.schedule (program root)) id p Protocol.RAStep q
      (Protocol.RAState.embed (RA.initial u))
  | .tso => Fault (Protocol.schedule (program root)) id p buffered q (xembed u)

def Checked (b : RaceLadder.Model) (p : Policy) (root : Nat) (q r : State X)
    (u : Mem) (es : List (Action Nat)) (v : Mem) : Prop :=
  Race b p root q u ∨ (clean p [] es = true ∧ Runs b root q r u es v)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
