module

public import Silmaril.SSA.SeaOfNodes.GCM.Dominance.Defs
public import Silmaril.Semantics.Dataflow.FiniteHeight.Thms
public import Mathlib.Order.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin

/-! # Reachability as a monotone finite-height dataflow solve over a supplied CFG inventory

Click's dissertation (Rice TR, Feb. 1995) §2 states the thesis's optimistic
assumption: initially assume nothing executes, and only mark a block
reachable once a reaching edge is proved. §§3.2–3.5 instantiate a monotone
finite-height framework and establish termination at the greatest fixed
point in the thesis's descending order. This file gives the dual, ascending
reading directly: reachability is a *may* fact (something becomes reachable
once *some* evidence proves it), so it is the **least** fixed point of an
ascending, finite-height operator, reached from the **bottom** (`⊥`, nothing
marked) -- the extremal initialization the thesis's optimistic assumption
describes, not an arbitrary start.

This reuses the existing generic finite-height solver
(`Silmaril.Semantics.Dataflow.FiniteHeight.HeightBound.solve`) and the
existing executable adjacency (`GCM.Dominance.hasEdge`). It supplies the
transfer function and height bound for the Boolean equations over the entry
and any supplied finite list of blocks. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (OpSignature)
open Silmaril.Semantics.Dataflow.FiniteHeight (HeightBound)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}

/-- Position `none` is the anonymous entry; `some i` is `blocks[i]`. A
closed-form finite index for the fixed inventory, independent of any
ambient `Fintype` instance for `Target Label`. -/
abbrev Ix (blocks : List (Target Label)) := Option (Fin blocks.length)

/-- Read the actual block named by an index. -/
def Ix.toBlockId {blocks : List (Target Label)} : Ix blocks → BlockId Label
  | none => none
  | some i => some (blocks.get i)

/-- The fact assignment: whether each indexed block is marked reachable. -/
abbrev State (blocks : List (Target Label)) := Ix blocks → Bool

variable [DecidableEq (Target Label)]

/-- A finite structural path from the anonymous entry through the supplied
indices. Each step follows an edge between their projected CFG blocks. -/
inductive IndexedEntryPath (cfg : Cfg Op Label Input Result) (blocks : List (Target Label)) :
    Ix blocks → Prop where
  | entry : IndexedEntryPath cfg blocks none
  | step {src : Ix blocks} {dst : Fin blocks.length}
      (path : IndexedEntryPath cfg blocks src)
      (edge : Dominance.hasEdge cfg src.toBlockId (some (blocks.get dst)) = true) :
      IndexedEntryPath cfg blocks (some dst)

/-- Every index, entry included, as a candidate predecessor. -/
def allIx (blocks : List (Target Label)) : List (Ix blocks) :=
  none :: (List.finRange blocks.length).map some

/-- One round of the reachability equations: the entry is always marked,
and any other block is marked once some already-marked predecessor has an
actual edge into it. This is `transfer n (⨆ m ∈ preds n, x m)` in Kildall's
shape (Optimising Compilers notes §2, p. 8), specialized to the Boolean
lattice with `∨` as join and the identity transfer except at the entry. -/
def transfer (cfg : Cfg Op Label Input Result) (blocks : List (Target Label))
    (state : State blocks) : State blocks
  | none => true
  | some i =>
    state (some i) ||
      (allIx blocks).any fun j =>
        state j && Dominance.hasEdge cfg (Ix.toBlockId j) (some (blocks.get i))

private theorem bool_le_iff_imp {a b : Bool} : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem transfer_mono (cfg : Cfg Op Label Input Result) (blocks : List (Target Label)) :
    Monotone (transfer cfg blocks) := by
  intro x y le
  rw [Pi.le_def] at le ⊢
  rintro (_ | i)
  · rfl
  · rw [bool_le_iff_imp]
    simp only [transfer, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
    rintro (hx | ⟨j, hj, hxj, hedge⟩)
    · exact Or.inl (bool_le_iff_imp.mp (le (some i)) hx)
    · exact Or.inr ⟨j, hj, bool_le_iff_imp.mp (le j) hxj, hedge⟩

/-- The entry and every listed block strictly ascend to `true` in one step,
and no block has any further strict ascent: a two-point rank per block. -/
def heightBound (blocks : List (Target Label)) : HeightBound (State blocks) :=
  haveI : Fintype (Ix blocks) := inferInstanceAs (Fintype (Option (Fin blocks.length)))
  HeightBound.pi fun _ =>
    { rank := fun b => if b then 1 else 0
      bound := 1
      rank_strict := by decide
      rank_le := by decide }

/-- The monotone operator as a bundled order hom, ready for `HeightBound.solve`. -/
def transferHom (cfg : Cfg Op Label Input Result) (blocks : List (Target Label)) :
    State blocks →o State blocks :=
  ⟨transfer cfg blocks, transfer_mono cfg blocks⟩

/-- Sweep from the optimistic bottom (nothing marked) for exactly as many
rounds as there are indexed blocks. This is the thesis's extremal
initialization. The solver accepts the inventory as supplied and computes
the least fixed point relative to it. Its marks characterize `IndexedEntryPath`.
For whole-CFG structural reachability, callers can validate successor closure
with `Dominance.checkClosed` and identify the target via `Ix.toBlockId`. -/
def solve (cfg : Cfg Op Label Input Result) (blocks : List (Target Label)) : State blocks :=
  (heightBound blocks).solve (transferHom cfg blocks)

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability
