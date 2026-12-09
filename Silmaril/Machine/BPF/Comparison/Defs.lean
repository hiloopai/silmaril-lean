module

public import Silmaril.Machine.BPF.Safety.Defs

/-! # Comparing forward exploration with elimination of invalid candidates -/

@[expose] public section

namespace Silmaril.Machine.BPF.Comparison
open Verifier

universe u
variable {A : Type u} [DecidableEq A]

/-- A finite inductive certificate exists inside the given pool of abstract states. -/
def Within (entry : A) (step : Transfer A) (pool : List A) : Prop :=
  ∃ cert, cert ⊆ pool ∧ checkCert entry step cert = true

/-- Eliminate invalid nodes in simultaneous rounds. Stop when no node was removed. -/
def prune (step : Transfer A) : Nat → List A → List A
  | 0, pool => pool
  | n + 1, pool =>
    let keep := pool.filter (closedAt step pool)
    if keep.length = pool.length then pool else prune step n keep

/-- A strictly shrinking list can lose elements at most `pool.length` times. -/
def pruneCheck (entry : A) (step : Transfer A) (pool : List A) : Bool :=
  decide (entry ∈ prune step pool.length pool)

/-- Count outgoing edges with multiplicity. Failure contributes no edges. -/
def edges (step : Transfer A) (pool : List A) : Nat :=
  (pool.map fun a => ((step a).getD []).length).sum

/-- One pop for entry and at most one further pop per listed edge. -/
def budget (step : Transfer A) (pool : List A) : Nat := 1 + edges step pool

/-- Forward checker for the same candidate pool. Extra unreachable candidates are harmless. -/
def workCheck (entry : A) (step : Transfer A) (pool : List A) : Bool :=
  let seen := explore step (budget step pool) [entry] []
  checkCert entry step seen && seen.all fun a => decide (a ∈ pool)

open Extended ISA ISA.Extended
variable {H K : Type}

/-- Fix any executable candidate producer for programs, without trusting its output. -/
abbrev Producer (H K : Type) := Program H K → List Safety.Facts

def pruneProgram (pool : Producer H K) : Checker (Program H K) :=
  fun p => pruneCheck Safety.entry (Safety.transfer p) (pool p)

def workProgram (pool : Producer H K) : Checker (Program H K) :=
  fun p => workCheck Safety.entry (Safety.transfer p) (pool p)

def pruneBytes (order : Endian) (profile : Profile) (features : Features)
    (pool : Producer Imm KfuncId) : Checker (List Byte) :=
  translated (fromBytes order profile features) (pruneProgram pool)

def workBytes (order : Endian) (profile : Profile) (features : Features)
    (pool : Producer Imm KfuncId) : Checker (List Byte) :=
  translated (fromBytes order profile features) (workProgram pool)

/-- Pool produced by the original forward traversal up to a fixed budget. -/
def discovered (fuel : Nat) : Producer H K :=
  fun p => explore (Safety.transfer p) fuel [Safety.entry] []

/-- Safe in the VM, but abstractly both jump successors must be checked. -/
def deadArm : List Concrete :=
  [.core (.alu .w64 .mov 0 (.imm 0)), .core (.jump .w64 .eq 0 (.imm 0) 1),
   .core (.neg .w64 9), .core .exit]

end Silmaril.Machine.BPF.Comparison
