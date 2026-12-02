module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork (splitFootprints)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (cycle_at)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (step_project step_lift bound_step park_length)

private theorem other_cycle {m : Model} {loops : Layout} {fs fs' : List Footprint}
    {plans plans' : Spin.Tree.Plans} {t s t' s' : Sparse.State} {j k : Nat} {loop : Site}
    (policy : Footprints m loops fs) (found : loops.at k = some loop)
    (apart : k ≠ j) (footprint : fs[k]? = some []) (noPlan : plans[k]? = some none)
    (change : Spin.Tree.PeerChange m j fs plans t s fs' plans' t' s') :
    fs'[k]? = some [] ∧ plans'[k]? = some none ∧
      ∀ p ∈ loop.footprint, Keeps p t t' ∧ Keeps p s s' := by
  cases change with
  | ordinary selected effect =>
    exact ⟨footprint, noPlan, fun p member =>
      effect_other effect (fun q inside => policy.apart found selected member inside)⟩
  | @birth plan atPlan split =>
    have fpBound := (List.getElem?_eq_some_iff.mp footprint).1
    have planBound := (List.getElem?_eq_some_iff.mp noPlan).1
    refine ⟨?_, ?_, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · rw [splitFootprints, List.getElem?_append_left (by simpa using fpBound),
        List.getElem?_set_ne apart.symm]
      exact footprint
    · rw [Spin.Tree.consume, List.getElem?_append_left (by simpa using planBound),
        List.getElem?_set_ne apart.symm]
      exact noPlan

private theorem preserve_policy {m : Model} {loops : Layout} {fs fs' : List Footprint}
    {plans plans' : Spin.Tree.Plans} {t s t' s' : Sparse.State} {j : Nat}
    (policy : Footprints m loops fs)
    (change : Spin.Tree.PeerChange m j fs plans t s fs' plans' t' s') :
    Footprints m loops fs' := by
  cases change with
  | ordinary => exact policy
  | birth _ split => exact split_policy policy split

theorem match_noncyclic {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {framedRel : List Footprint → Pool → Pool → Prop}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (transport : Spin.Entry.FrameTransport m framedRel) (policy : Footprints m loops fs)
    (before : Related m loops framedRel fs plans t s) (visible : loops.at j = none)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    ∃ sourceSpawned fs' plans' s', Fork.Step m.sourceProgram s (j + 1) sourceSpawned s' ∧
      Footprints m loops fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      Spin.Tree.PeerChange m j fs plans t.state s.state fs' plans' t'.state s'.state ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans := by
  obtain ⟨sourceSpawned, fs', plans', projected, edge, _, tree, change, budget⟩ :=
    Spin.Tree.match_peer_effect transport policy.ordinary before.tree (step_project before.targetBound visible actual)
  obtain ⟨s', source, rfl⟩ := step_lift before.sourceBound edge
  change Spin.Tree.PeerChange m j fs plans t.state s.state fs' plans' t'.state s'.state at change
  refine ⟨sourceSpawned, fs', plans', s', source, preserve_policy policy change,
    ⟨bound_step before.targetBound actual, bound_step before.sourceBound source, tree, ⟨?_⟩⟩,
    change, by simpa only [park_length] using budget⟩
  intro k loop found
  obtain ⟨footprint, noPlan, cycle, frame⟩ := before.cycles.atSlot found
  have apart : k ≠ j := by
    rintro rfl
    rw [visible] at found
    cases found
  obtain ⟨fp', plan', keeps⟩ := other_cycle policy found apart footprint noPlan change
  obtain ⟨_, _, atT, atS, _⟩ := cycle_at cycle
  have notSelected : k + 1 ∉ [j + 1] := fun member => apart (Nat.succ.inj (List.mem_singleton.mp member))
  have sameT := Fork.Fair.steps_other (.cons actual .refl) (List.getElem?_eq_some_iff.mp atT).1 notSelected
  have sameS := Fork.Fair.steps_other (.cons source .refl) (List.getElem?_eq_some_iff.mp atS).1 notSelected
  exact ⟨fp', plan', by simpa only [sameT, sameS] using cycle, frame_of_keeps frame keeps⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
