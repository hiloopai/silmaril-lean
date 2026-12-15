module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
public import Silmaril.X86.MemoryModel.OpAx.Thms
public import Silmaril.X86.MemoryModel.Lattice.Thms

/-!
# Comparing Sail with axiomatic x86 executions

OpAx enumerates threads by natural numbers and observes the ordered events
of each thread separately. Empty trailing threads are immaterial.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge

open Silmaril.X86.MemoryModel.Tso

abbrev Word := List (XEvent Nat)

def lane (t : Nat) (es : Word) : Word := es.filter fun e => decide (e.thread = t)

/-- Include the empty-word requirement for thread IDs outside the table. -/
def Projects (es : Word) (p : List Word) : Prop :=
  ∀ t, lane t es = (p[t]?).getD []

/-- Recover a finite table from a word even when the IDs are sparse. -/
def lanes (es : Word) : List Word :=
  List.ofFn fun i : Fin (es.foldr (fun e n => max (e.thread + 1) n) 0) => lane i es

/-- The semantics of the existing LambdaSSA lowerings on the per-thread
words. No global interleaving or candidate is chosen here. -/
def localEval (q : Nat → BlockBridge.Cursor) (p : List Word) (v : Nat → BlockBridge.Val) : Prop :=
  ∀ t, BlockBridge.replay (q t) t ((p[t]?).getD []) (v t)

/-- Use the two existing store-buffering blocks at IDs 0 and 1. All other
threads have already returned the same byte. -/
def sb : Nat → BlockBridge.Cursor
  | 0 => BlockBridge.SB.start false
  | 1 => BlockBridge.SB.start true
  | _ => ⟨.yield 0, fun _ => BlockBridge.SB.zeros false⟩

end Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge
