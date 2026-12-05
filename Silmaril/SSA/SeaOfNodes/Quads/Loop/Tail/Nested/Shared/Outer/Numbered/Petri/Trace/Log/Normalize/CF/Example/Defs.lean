module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.Example.Defs
public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Completeness.Example.Defs

/-! Compare the original early-entry 152 log with a different legal firing order. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Example

open SeaOfNodes.Loop.MLIR.CF (evalOp model)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open RVSDG.NestedTheta.Petri (pending)
open Silmaril.MLIR.Arith (Env Width)
open RVSDG.NestedTheta.Petri.Replay (tupleDecEq)
open Diamond.MLIR.CF.Example (input ports regs)
open Log.Example (showSlot)
open Log.Normalize.Example (plan flat sourceWithOverwrite)

def alternate : List (RootMark plan) :=
  Completeness.Example.childLast plan input 200 (pending semantics (emitted plan))

def sameRow (a b : Observation regs 12) : Bool :=
  letI := tupleDecEq colourEq ports
  decide (a.old = b.old ∧ a.occurrence = b.occurrence ∧ a.outer = b.outer ∧
    a.restarts = b.restarts ∧ a.next = b.next)

def rows : List (Observation regs 12) := originalObservations plan flat

def seeEdges : List ((Nat × Nat) × Nat × (Nat × Nat) × Nat) :=
  rows.map fun seen =>
    let latch := latchOccurrence plan seen
    ((seen.occurrence.1.val, seen.occurrence.2.val), showSlot seen.outer,
      (latch.1.val, latch.2.val), showSlot seen.next)

def budget : Nat := sourceVisits plan model rows.length input + 1

def resultAt (fuel : Nat) : Option Nat :=
  ((MLIR.CF.lower plan).run evalOp fuel (encodeValues input)).map (fun env => (env.get .here).toNat)

def accepted : Bool := (scanNormalized plan input flat).isSome && (scanNormalized plan input alternate).isSome

def sameEnv : {types : List Width} → Env types → Env types → Bool
  | [], .nil, .nil => true
  | _ :: _, .cons x xs, .cons y ys => x == y && sameEnv xs ys

def phiAgrees : Bool :=
  match Shared.MLIR.CF.InnerPhi.readRows plan.toRoutes, MLIR.CF.Phi.readRows plan with
  | some inner, some outer =>
    rows.all fun seen =>
      let (occurrence, bank) := (cfPacketsAt plan inner outer input seen.old).2
      occurrence == seen.occurrence && sameEnv bank (encodeValues seen.outer)
  | _, _ => false

def report :=
  (Log.Normalize.Example.preheaderReadyAtEntry, accepted, Completeness.Example.distinctInner plan flat alternate,
    List.isEqv rows (originalObservations plan alternate) sameRow,
    seeEdges, phiAgrees, rows.all (fun seen => cfLatchOccurrence plan input seen.old == some (latchOccurrence plan seen)),
    budget, resultAt budget, resultAt (budget - 1))

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Example
