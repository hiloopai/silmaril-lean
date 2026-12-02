module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Relational
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Scheduler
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

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (CallerFrames EntryPosition)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site park)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away)

/-- Replay the physical caller at slot zero, retaining its exact or
paired-overwrite effect and rank obligation. -/
theorem caller_moves {m : Model} {reads : Sparse.Place → Prop} {names : Helpers} {plan : List ScopeSite}
    (scopes : ScopePrograms m plan reads)
    (helpers : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Spin.Tree.MultiLoop.Relational.CallerMoves m (EntryPosition m (Phase m plan reads names)) (Away plan) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.caller_move scopes helpers entry separate zero

/-- Safety, matching returns and fair transfer for the full closed relation. -/
theorem adequacy {m : Model} {reads : Sparse.Place → Prop} {names : Helpers} {plan : List ScopeSite}
    {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (scopes : ScopePrograms m plan reads)
    (helpers : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Spin.Tree.MultiLoop.Tables m loops)
    (policy : Spin.Tree.MultiLoop.Relational.Footprints m loops fs)
    (related : Spin.Tree.MultiLoop.Relational.Related m loops
      (CallerFrames m (EntryPosition m (Phase m plan reads names)) (Away plan)) fs plans t s)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, Away plan p)
    (safe : Fork.Finite.Safe m.sourceProgram s) :
    Spin.Tree.MultiLoop.Relational.Adequacy m loops
      (CallerFrames m (EntryPosition m (Phase m plan reads names)) (Away plan)) plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.adequacy scopes helpers entry separate zero tables policy related admitted safe

/-- Derive shared-writer adequacy from literal aliased InitCall, certified ordinary
fork trees and cyclic peers, and physical source safety. -/
theorem literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite} {names : Helpers}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : EntryBodies programT programS names argGT argGS reads allowed rel)
    (helpersG : Tables programT programS names reads allowed rel)
    (zero : rel (.integer 0) (.integer 0))
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (incomingCycles : Spin.Tree.MultiLoop.Relational.InitialSlots loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicCycles : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint,
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p)
    (apart : ∀ {j k : Nat} {loop : Site} {fp : Footprint}, loops.at j = some loop → fs[k]? = some fp →
      ∀ {p q : Sparse.Place}, p ∈ loop.footprint → q ∈ fp → p.location.1 ≠ q.location.1)
    (loopDisjoint : ∀ {j k left right}, loops.at j = some left → loops.at k = some right →
      j ≠ k → ∀ {p q : Sparse.Place}, p ∈ left.footprint → q ∈ right.footprint → p.location.1 ≠ q.location.1)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧ programS loop.name = some (loop.fn false) ∧ loop.Certified rel)
    (safe : Fork.Finite.Safe programS (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Spin.Tree.MultiLoop.Relational.Adequacy m loops
        (CallerFrames m (EntryPosition m (Phase m plan reads names)) (Away plan)) plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.literal_adequacy related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers
    bodyG helpersG zero sites readApart stores otherBlocks peers incomingCycles targetBound sourceBound
    publicCycles apart loopDisjoint publicPeers pairwise tables safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters
