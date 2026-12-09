module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Binding

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open OpenCall (Program ScalarRel seq)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Separate)
open Concurrent (PoolSafe Reducible)
open Callee.Read (AccessEffect)
open Readers (ReadSites CallAdvance ActiveReaderUsing)
open Fork.Family.Spin.Tree (CallerFrames EntryPosition)
open Fork.Family.Spin.Tree.MultiLoop (Layout Adequacy Loops park)
open Fork.Family.Spin.Tree.ProtectedBridge (ReplayNoFork)
open Fork
open Fork.Family
open Entry (RootWithAliases OwnersBelow)
open Scheduled (initial model)
open Readers.Loop.Scoped.Protected (IncomingSite)
open Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away)

/-- The write chain is a valid open template under the given binder. -/
theorem capturedStores_template (names : Helpers) (name : String) (sites : List Sparse.Place) :
    Template names (capturedStores name sites) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.capturedStores_template names name sites

/-- Binding the saved value specializes each concrete store in the list. -/
theorem capturedStores_bind (name : String) (sites : List Sparse.Place) (v : Sparse.Scalar) :
    (capturedStores name sites).bindResult (some name) (.val [v]) =
      sites.foldr (fun p rest => seq (Callee.store p v) rest) (.val [v]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.capturedStores_bind name sites v

/-- Substitution of related captured scalars certifies every store and the returned value. -/
theorem capturedStores_body {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    (name : String) {sites : List Sparse.Place} {v w : Sparse.Scalar} (values : rel v w)
    (allowed : ∀ p ∈ sites, writes p) :
    Body names reads writes rel
      ((capturedStores name sites).bindResult (some name) (.val [v]))
      ((capturedStores name sites).bindResult (some name) (.val [w])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.capturedStores_body name values allowed

/-- Compose a related scalar computation with any finite chain of admitted stores. -/
theorem bind_captured_stores {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (head : Body names reads writes rel a b) (name : String)
    {sites : List Sparse.Place} (allowed : ∀ p ∈ sites, writes p) :
    Body names reads writes rel (.letE (some name) a (capturedStores name sites))
      (.letE (some name) b (capturedStores name sites)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.bind_captured_stores head name allowed

/-- The helper grammar generates real paired primitive steps with an exact residual
certificate, including invocation, nested return, and sequencing.
The dispatch case takes a real step before using the installed body's certificate. -/
theorem prim {target source : Program} {names : Helpers} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables target source names reads writes rel)
    (world : StateRel rel view owners t s)
    (read : ReadSites reads view owners loc t s)
    (write : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (body : Body names reads writes rel a b) (running : a.toResult = none)
    (sourceReady : Reducible (Scheduled.Step source) s b) :
    ∃ c d t' s', Source.PrimStep (Allocation.Head target) a t c t' [] ∧
      Source.PrimStep (Allocation.Head source) b s d s' [] ∧
      Body names reads writes rel c d ∧ AccessEffect writes rel t s t' s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.prim tables world read write body running sourceReady

/-- The active source redex cannot focus a fork, even before progress is known. -/
theorem source_no_fork_focus {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {frames : List Source.Frame} {child : Source.Expr}
    (pending : Pending m reads names a b) :
    seq b m.restGS ≠ Source.fill frames (.fork child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.source_no_fork_focus pending

/-- Compute the exact paired effect before imposing a peer framing policy. -/
theorem advance_effect {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (held : ActiveReaderUsing m reads t s)
    (pending : Pending m reads names a b)
    (sourceReady : Reducible (Scheduled.Step m.sourceProgram) s (seq b m.restGS)) :
    EffectAdvance m reads names a b t s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.advance_effect tables entry separate held pending sourceReady

/-- Any actual scheduled callee selection matches a source selection and preserves
the active relation and all policy-approved peer bytes and borrow trees. -/
theorem advance {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (held : ActiveReaderUsing m reads t s)
    (pending : Pending m reads names a b)
    (sourceReady : Reducible (Scheduled.Step m.sourceProgram) s (seq b m.restGS)) :
    CallAdvance m (Pending m reads names) (ActiveReaderUsing m reads)
      m.restGT m.restGS a b t s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.advance tables entry separate held pending sourceReady

/-- The active grammar plugs into the existing activation and cleanup caller. -/
theorem tail_caller {m : Model} {reads : Sparse.Place → Prop} {names : Helpers}
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    PhysicalCaller m (Tail m reads names) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.tail_caller tables entry separate zero

/-- The caller remains non-forking in every physical singleton replay, at any
shared state with the given phase certificate. -/
theorem phase_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {names : Helpers} {t s : Slot}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (phase : Phase m plan reads names t s) : ReplayNoFork m.sourceProgram s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.phase_replay_no_fork scopes tables entry phase

/-- The physical slot-zero scheduler interface uses reachable source safety
through the checked no-fork projection. -/
theorem caller {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {names : Helpers}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Fork.Family.Spin.Tree.Caller m (Phase m plan reads names) (Away plan) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.caller scopes tables entry separate zero

/-- Literal aliased entry, guarded helper calls, finite fork trees and cyclic store
peers share the existing growing-pool safety, observations, and fair transfer. -/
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
    (bodyF : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : EntryBodies programT programS names argGT argGS reads allowed rel)
    (helpersG : Tables programT programS names reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧
      programS loop.name = some (loop.fn false) ∧ loop.Certified rel)
    (safe : Finite.Safe programS (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m loops (CallerFrames m (EntryPosition m (Phase m plan reads names)) (Away plan)) plans target source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.literal_adequacy related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG helpersG
    sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise tables safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
