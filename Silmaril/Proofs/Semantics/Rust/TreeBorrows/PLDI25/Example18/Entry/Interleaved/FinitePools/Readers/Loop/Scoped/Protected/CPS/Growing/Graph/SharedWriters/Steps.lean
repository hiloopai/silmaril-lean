module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Replay

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ActiveReaderUsing ReaderNext)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork (empty_step_iff)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite (empty_of_ready)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite (empty_or_focus)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site Cycling cycle_at cycle_progress cycle_step)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read (AccessEffect)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (overwrite_active_sites)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational (overwrite_frame)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

theorem callee_frame {m : Model} {fp : Footprint} {t s t' s' : Sparse.State}
    (effect : AccessEffect m.allowed m.scalarRel t s t' s') (frame : Frame m fp t s) :
    Frame m fp t' s' ∧ t'.blocks = t.blocks ∧ s'.blocks = s.blocks ∧
      t'.calls = t.calls ∧ s'.calls = s.calls := by
  cases effect with
  | pure => exact ⟨frame, rfl, rfl, rfl, rfl⟩
  | store _ values => exact ⟨overwrite_frame values frame, rfl, rfl, rfl, rfl⟩

theorem peer_frame {m : Model} {reads : Sparse.Place → Prop} {fp : Footprint}
    {t s t' s' : Sparse.State}
    (separate : ∀ p ∈ fp, Separate m p) (effect : PeerEffect m.scalarRel fp t s t' s')
    (held : ActiveReaderUsing m reads t s) (frame : Frame m fp t s) :
    ActiveReaderUsing m reads t' s' ∧ Frame m fp t' s' := by
  cases effect with
  | idle => exact ⟨held, frame⟩
  | @store _ _ p member values =>
    obtain ⟨_, oldT⟩ := (frame.target p member).allocated
    obtain ⟨_, oldS⟩ := (frame.source p member).allocated
    exact ⟨overwrite_active_sites (separate p member) values oldT oldS held, overwrite_frame values frame⟩

theorem source_ready {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {s : Pool}
    (atS : s.threads[0]? = some (.inl (seq b m.restGS)))
    (pending : Pending m reads names a b) (safe : Fork.Finite.Safe m.sourceProgram s) :
    Concurrent.Reducible (Scheduled.Step m.sourceProgram) s.state (seq b m.restGS) := by
  obtain ⟨spawned, next, actual⟩ := safe .refl atS
  rcases empty_or_focus actual with empty | ⟨frames, child, located⟩
  · subst spawned
    cases empty_step_iff.mp actual with
    | run found ordinary =>
      cases Option.some.inj (atS.symm.trans found)
      exact ⟨_, _, ordinary⟩
  · exact (source_no_fork_focus pending (Sum.inl.inj (Option.some.inj (atS.symm.trans located)))).elim

theorem match_callee {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {j : Nat} {loop : Site} {a b : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (atT : t.threads[0]? = some (.inl (seq a m.restGT)))
    (atS : s.threads[0]? = some (.inl (seq b m.restGS)))
    (pending : Pending m reads names a b) (held : ActiveReaderUsing m reads t.state s.state)
    (cycle : Cycling loop t.threads[j + 1]? s.threads[j + 1]?)
    (frame : Frame m loop.footprint t.state s.state)
    (safe : Fork.Finite.Safe m.sourceProgram s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      (∃ nextT nextS, t'.threads[0]? = some nextT ∧ s'.threads[0]? = some nextS ∧
        ReaderNext (Pending m reads names) m.restGT m.restGS nextT nextS) ∧
      ActiveReaderUsing m reads t'.state s'.state ∧
      AccessEffect m.allowed m.scalarRel t.state s.state t'.state s'.state ∧
      Cycling loop t'.threads[j + 1]? s'.threads[j + 1]? ∧ Frame m loop.footprint t'.state s'.state ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) := by
  obtain ⟨nextT, nextS, ht, hs, stepT, unique, stepS, after, world, effect⟩ :=
    advance_effect tables entry separate held pending (source_ready atS pending safe)
  have eT := lift_step stepT
  have empty := empty_of_ready atT ⟨_, _, eT⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run expr next state found edge =>
    cases Option.some.inj (atT.symm.trans found)
    obtain ⟨rfl, rfl⟩ := unique ((Scheduled.activation_step_iff ⟨_, _, stepT⟩).mp edge)
    have boundT := (List.getElem?_eq_some_iff.mp atT).1
    have boundS := (List.getElem?_eq_some_iff.mp atS).1
    refine ⟨rfl, s.replace 0 nextS hs, empty_step_iff.mpr (.run atS (lift_step stepS)),
      ⟨_, nextS, List.getElem?_set_self boundT, List.getElem?_set_self boundS, after⟩,
      world, effect, ?_, (callee_frame effect frame).1, fun _ ne => ⟨replace_other ne, replace_other ne⟩⟩
    simpa only [replace_other (Nat.succ_ne_zero j)] using cycle

theorem match_peer {m : Model} {reads : Sparse.Place → Prop} {loops : Layout}
    {j : Nat} {loop : Site} {t s t' : Pool} {spawned : List Source.Expr}
    (tables : Fork.Family.Spin.Tree.MultiLoop.Tables m loops) (found : loops.at j = some loop)
    (separate : ∀ p ∈ loop.footprint, Separate m p)
    (held : ActiveReaderUsing m reads t.state s.state)
    (cycle : Cycling loop t.threads[j + 1]? s.threads[j + 1]?)
    (frame : Frame m loop.footprint t.state s.state)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      t'.threads[0]? = t.threads[0]? ∧ s'.threads[0]? = s.threads[0]? ∧
      ActiveReaderUsing m reads t'.state s'.state ∧
      Cycling loop t'.threads[j + 1]? s'.threads[j + 1]? ∧ Frame m loop.footprint t'.state s'.state ∧
      PeerEffect m.scalarRel loop.footprint t.state s.state t'.state s'.state ∧
      (∀ i, i ≠ j + 1 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) := by
  obtain ⟨e, f, atT, atS, phases⟩ := cycle_at cycle
  have empty := empty_of_ready atT (cycle_progress tables found frame.target phases) actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run expr next state lookup edge =>
    cases Option.some.inj (atT.symm.trans lookup)
    obtain ⟨_, nextS, stateS, sourceEq, edgeS, after, effect⟩ :=
      cycle_step tables found frame.target frame.source phases edge
    cases Sum.inl.inj sourceEq
    obtain ⟨nextWorld, nextFrame⟩ := peer_frame separate effect held frame
    have boundT := (List.getElem?_eq_some_iff.mp atT).1
    have boundS := (List.getElem?_eq_some_iff.mp atS).1
    refine ⟨rfl, s.replace (j + 1) nextS stateS, empty_step_iff.mpr (.run atS edgeS),
      List.getElem?_set_ne (Nat.succ_ne_zero j), List.getElem?_set_ne (Nat.succ_ne_zero j),
      nextWorld, ?_, nextFrame, effect, fun _ ne => ⟨replace_other ne, replace_other ne⟩⟩
    simpa only [Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Pool.replace, List.getElem?_set_self boundT, List.getElem?_set_self boundS] using after

private theorem strict_frame {m : Model} {q : Sparse.Place} {t s t' s' : Sparse.State}
    (policy : PhaseScheduler.Peer.Policy m q) (effect : AccessEffect m.allowed m.scalarRel t s t' s') :
    PhaseScheduler.Peer.Keeps q t t' ∧ PhaseScheduler.Peer.Keeps q s s' := by
  cases effect with
  | pure => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  | @store place v w allowed values =>
    have apart : q.location ≠ place.location := fun eq => policy.callees place allowed (congrArg Prod.fst eq)
    exact ⟨⟨by simp [OpenCall.overwrite, apart], rfl⟩, ⟨by simp [OpenCall.overwrite, apart], rfl⟩⟩

theorem match_callee_slots {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {loops : Layout} {j : Nat} {loop : Site} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {a b : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (atT : t.threads[0]? = some (.inl (seq a m.restGT)))
    (atS : s.threads[0]? = some (.inl (seq b m.restGS)))
    (pending : Pending m reads names a b) (held : ActiveReaderUsing m reads t.state s.state)
    (found : loops.at j = some loop) (policy : Spin.Tree.MultiLoop.Relational.Footprints m loops fs)
    (slots : Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t s) (safe : Fork.Finite.Safe m.sourceProgram s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      (∃ nextT nextS, t'.threads[0]? = some nextT ∧ s'.threads[0]? = some nextS ∧
        ReaderNext (Pending m reads names) m.restGT m.restGS nextT nextS) ∧
      ActiveReaderUsing m reads t'.state s'.state ∧ Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t' s' ∧
      KeepsOthers fs 0 t s t' s' := by
  obtain ⟨_, _, cycle, frame⟩ := slots.atSlot found
  obtain ⟨empty, s', matched, residual, world, effect, _, _, other⟩ :=
    match_callee tables entry separate atT atS pending held (j := j) cycle frame safe actual
  refine ⟨empty, s', matched, residual, world, ⟨?_⟩, ⟨other, ?_⟩⟩
  · intro k current atLoop
    obtain ⟨fp, noPlan, code, bytes⟩ := slots.atSlot atLoop
    obtain ⟨keepT, keepS⟩ := other (k + 1) (Nat.succ_ne_zero k)
    exact ⟨fp, noPlan, by simpa only [keepT, keepS] using code, (callee_frame effect bytes).1⟩
  · intro k fp atFootprint _ q member
    exact strict_frame (policy.ordinary.permit atFootprint member) effect

theorem match_peer_slots {m : Model} {reads : Sparse.Place → Prop} {loops : Layout}
    {j : Nat} {loop : Site} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (tables : Spin.Tree.MultiLoop.Tables m loops) (found : loops.at j = some loop)
    (policy : Spin.Tree.MultiLoop.Relational.Footprints m loops fs) (slots : Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t s)
    (held : ActiveReaderUsing m reads t.state s.state)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      ActiveReaderUsing m reads t'.state s'.state ∧ Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t' s' ∧
      KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨empty, _, s', matched, after, keeps, effect⟩ := Spin.Tree.MultiLoop.Relational.match_selected tables found policy slots actual
  have frame := (slots.atSlot found).2.2.2
  exact ⟨empty, s', matched, (peer_frame (policy.separate found) effect held frame).1, after, keeps⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters
