module

public import Silmaril.SSA.Refinement.TypedEndpoints.Sharpness.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Examples.Thms

/-!
# A heap machine with blocked reads

Independent instantiation of **Neel Krishnaswami**'s *ssa-v2*
`notes/concurrent/refinement.md` §4.4 example at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Only the read instruction of his untyped heap machine is changed.
-/

@[expose] public section

namespace SSA.Refinement.TypedEndpoints.BlockedRead

open Nom
open Pool.LocalOutcomes.Examples (read peer)

noncomputable section

/-- Reads are defined with no outcome, even on an owned cell.
Choice, allocation, writes and frees retain the heap semantics. -/
def machine : Machine ℕ (heapSig ℕ) (Heap ℕ) where
  step a w := if a.kind matches .read then some ∅ else (heapMachine ℕ).step a w

/-- Binary choice is unchanged. -/
def flip : machine.Sched where
  ch := heapSched.ch
  l := heapSched.l
  r := heapSched.r
  ne := heapSched.ne
  fix_ch := heapSched.fix_ch
  fix_res := heapSched.fix_res
  step_eq := heapSched.step_eq

def zero : Val ℕ := .num 0

/-- Read cell 1 and return zero, or return zero directly. -/
def choice : Tree (heapSig ℕ).R (Val ℕ) :=
  flip.oplus (Tree.node read fun _ => Tree.ret zero) (Tree.ret zero)

/-- In this example the running thread owns `peer`, the singleton heap at 1. -/
def names : Finset ℕ := supp read ∪ supp zero ∪ supp peer.1

end

end SSA.Refinement.TypedEndpoints.BlockedRead
