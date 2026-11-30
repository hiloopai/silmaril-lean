module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Defs
public import Mathlib.Logic.Function.Iterate

/-! Bounded bottom iteration over a finite inventory of typed CFG blocks. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Silmaril.Semantics.Dataflow (Flat)
open Values (Facts)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}

namespace Solver

/-- The ambient state may have infinitely many coordinates. Outside the listed
sources and destinations the marks and facts must be bottom. -/
structure Supported (blocks : List (Target Label)) (state : State Label Input) : Prop where
  marked : ∀ target ∉ blocks, state.marked (some target) = false
  recorded : ∀ source ∉ NaturalLoop.vertices blocks, ∀ slot, state.recorded source slot = false
  arguments : ∀ target ∉ blocks, state.arguments target = ⊥

/-- Nothing is initially marked, recorded, or known, including the entry.
The first sweep installs the entry mark and the supplied seed. -/
def initial : State Label Input :=
  ⟨fun _ => false, fun _ _ => false, ⊥, fun _ => ⊥⟩

/-- A typed context has one fact coordinate per binder. -/
def factsRank : {Γ : List Width} → Facts Γ → Nat
  | [], _ => 0
  | _ :: _, facts => Flat.rank (facts _ .here) + factsRank (fun w name => facts w (.there name))

/-- Sum the Boolean ranks of the vertex and source-slot occurrences.
Each entry or destination argument contributes its flat information rank. -/
def rank (blocks : List (Target Label)) (state : State Label Input) : Nat :=
  ((NaturalLoop.vertices blocks).map fun src => (state.marked src).toNat).sum +
  ((sourceSlots blocks).map fun (src, slot) => (state.recorded src slot).toNat).sum +
  factsRank state.entryFacts +
  (blocks.map fun target => factsRank (state.arguments target)).sum

/-- One increase per vertex mark or slot, and two per typed fact coordinate.
Repeated inventory entries only enlarge the budget. -/
def budget (blocks : List (Target Label)) (input : List Width) : Nat :=
  (NaturalLoop.vertices blocks).length + (sourceSlots blocks).length +
  2 * input.length + (blocks.map fun target => 2 * target.1.length).sum

variable [DecidableEq (Target Label)]

/-- Run the shared simultaneous sweep for the inventory's rank budget. -/
def solve (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (blocks : List (Target Label)) (seed : Facts Input) : State Label Input :=
  (step cfg evalOp blocks seed)^[budget blocks Input] initial

/-- Admit a whole-CFG solve only if the inventory contains the structural
successors of the entry and every listed block. -/
def solveChecked (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (blocks : List (Target Label)) (seed : Facts Input) : Option (State Label Input) :=
  if Dominance.checkClosed cfg blocks then some (solve cfg evalOp blocks seed) else none

end Solver

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global
