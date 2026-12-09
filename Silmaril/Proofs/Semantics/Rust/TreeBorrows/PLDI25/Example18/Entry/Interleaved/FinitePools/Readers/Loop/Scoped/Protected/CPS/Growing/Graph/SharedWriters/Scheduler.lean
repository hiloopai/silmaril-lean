module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Relational

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (CallerFrames EntryPosition)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site park)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph (caller_move)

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
  Spin.Tree.MultiLoop.Relational.adequacy_for
    (Spin.Tree.caller_with_entry (caller scopes helpers entry separate zero))
    (caller_move scopes helpers entry separate zero) Spin.Tree.MultiLoop.Relational.cps_overwrite
    admitted tables policy related safe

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
        (CallerFrames m (EntryPosition m (Phase m plan reads names)) (Away plan)) plans target source := by
  obtain ⟨block, policy, scopes, separate, related, admitted⟩ :=
    Spin.Tree.MultiLoop.Relational.literal_related_using (fun m => Pending m reads names)
      related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers sites readApart
      stores otherBlocks peers incomingCycles targetBound sourceBound publicCycles apart loopDisjoint publicPeers pairwise
  exact ⟨block, adequacy scopes helpersG bodyG separate zero
    ⟨fun found => (tables found).1, fun found => (tables found).2.1, fun found => (tables found).2.2⟩
    policy related admitted safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.SharedWriters
