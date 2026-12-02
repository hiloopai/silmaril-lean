module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Steps
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ActiveReaderUsing ReaderNext)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site Cycling)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read (AccessEffect)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

/-- A checked callee effect renews all peer permits and public bytes, including at the selected store location. Calls and borrow trees stay fixed. -/
theorem callee_frame {m : Model} {fp : Footprint} {t s t' s' : Sparse.State}
    (effect : AccessEffect m.allowed m.scalarRel t s t' s') (frame : Frame m fp t s) :
    Frame m fp t' s' ∧ t'.blocks = t.blocks ∧ s'.blocks = s.blocks ∧
      t'.calls = t.calls ∧ s'.calls = s.calls :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.callee_frame effect frame

/-- A certified cyclic write keeps the active callee’s store and read permits, including at a shared byte. Its residual syntax is independent of the overwritten heap. -/
theorem peer_frame {m : Model} {reads : Sparse.Place → Prop} {fp : Footprint}
    {t s t' s' : Sparse.State}
    (separate : ∀ p ∈ fp, Separate m p) (effect : PeerEffect m.scalarRel fp t s t' s')
    (held : ActiveReaderUsing m reads t s) (frame : Frame m fp t s) :
    ActiveReaderUsing m reads t' s' ∧ Frame m fp t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.peer_frame separate effect held frame

/-- Obtain actual source progress from safety of the original physical pool. -/
theorem source_ready {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {s : Pool}
    (atS : s.threads[0]? = some (.inl (seq b m.restGS)))
    (pending : Pending m reads names a b) (safe : Fork.Finite.Safe m.sourceProgram s) :
    Concurrent.Reducible (Scheduled.Step m.sourceProgram) s.state (seq b m.restGS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.source_ready atS pending safe

/-- Match any physical active callee selection at zero. Each other slot keeps its lookup, and the supplied cyclic footprint keeps its paired public frame. -/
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
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.match_callee tables entry separate atT atS pending held cycle frame safe actual

/-- Match any physical cyclic selection and preserve both caller lookups and the active world at its current phase. -/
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
      (∀ i, i ≠ j + 1 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.match_peer tables found separate held cycle frame actual

/-- Lift a checked active callee selection to all certified cyclic frames. Every ordinary and pending fork footprint keeps its exact bytes and trees. -/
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
      KeepsOthers fs 0 t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.match_callee_slots tables entry separate atT atS pending held found policy slots safe actual

/-- Match a checked cyclic selection beside an active caller. The selected script renews all cyclic frames and preserves the active reader world and every strict ordinary frame. -/
theorem match_peer_slots {m : Model} {reads : Sparse.Place → Prop} {loops : Layout}
    {j : Nat} {loop : Site} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (tables : Spin.Tree.MultiLoop.Tables m loops) (found : loops.at j = some loop)
    (policy : Spin.Tree.MultiLoop.Relational.Footprints m loops fs) (slots : Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t s)
    (held : ActiveReaderUsing m reads t.state s.state)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      ActiveReaderUsing m reads t'.state s'.state ∧ Spin.Tree.MultiLoop.Relational.Slots m loops fs plans t' s' ∧
      KeepsOthers fs (j + 1) t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.match_peer_slots tables found policy slots held actual

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters
