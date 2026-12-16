module

public import Silmaril.SSA.Refinement.LocalOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms

/-! # Testing ownership on the standard heap

New one-thread examples for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/refinement.md` §4.11. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.Pool.LocalOutcomes.Examples

open Nom SepAlg
open scoped ProdAlg

noncomputable section

abbrev State := Part ℕ (Heap ℕ) Unit

/-- No owned heap or tokens. -/
def empty : State := (Heap.empty, FMap.empty, FMap.empty, FMap.empty)

/-- All examples use empty tables and tokens. -/
def sem (_ : Unit) : Set State := {empty}

/-- The environment owns the only cell. -/
def peer : State := (Heap.single 1 (.num 0), empty.2)

abbrev read : (heapSig ℕ).Act := ⟨.read, 1⟩
abbrev free : (heapSig ℕ).Act := ⟨.free, 1⟩
abbrev alloc : (heapSig ℕ).Act := ⟨.alloc, .num 0⟩
abbrev choose : (heapSig ℕ).Act := ⟨.ch, Tick.tick⟩

/-- One action. The reply is the result of the thread. -/
def call (a : (heapSig ℕ).Act) : Tree (thrSigF ℕ Unit (heapSig ℕ)).R ((heapSig ℕ).Ret a.kind) :=
  Tree.node ⟨.inl a.kind, a.arg⟩ Tree.ret

/-- The only live thread owns nothing. -/
def test (a : (heapSig ℕ).Act) : Cfg ℕ (heapSig ℕ) (Heap ℕ) Unit ((heapSig ℕ).Ret a.kind) :=
  Cfg.closed 0 (call a) empty

/-- Example without I0. Every action is defined and has zero outcomes. -/
def blocked : Machine ℕ (heapSig ℕ) (Heap ℕ) where
  step _ _ := some ∅

end

end SSA.Pool.LocalOutcomes.Examples
