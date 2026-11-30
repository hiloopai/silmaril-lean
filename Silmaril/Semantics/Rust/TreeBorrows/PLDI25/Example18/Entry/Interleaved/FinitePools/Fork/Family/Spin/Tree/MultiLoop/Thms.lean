module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Selection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Protected

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (PositionedFrames)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow IncomingSite EntryBodies ChildBodies)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (StablePermit)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program overwrite)

/-- Dispatch the certified loop body on the physical runtime. -/
theorem dispatch {program : Program} {loop : Site} {v : Sparse.Scalar}
    (installed : program loop.name = some (loop.fn v)) (s : Sparse.State) :
    Scheduled.Step program s loop.call (.inl (loop.body v)) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.dispatch installed s

/-- Take the actual public loop store under its stable permit. -/
theorem store {program : Program} {loop : Site} {v : Sparse.Scalar} {s : Sparse.State}
    (permit : StablePermit loop.place s) :
    Scheduled.Step program s (loop.body v) (.inl loop.discard) (overwrite s loop.place.location v) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.store permit

/-- Every certified loop slot is live on both physical pools. -/
theorem active {loops : Layout} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {j : Nat} {loop : Site} (cycles : Loops loops fs plans t s) (found : loops.at j = some loop) :
    activeAt t (j + 1) ∧ activeAt s (j + 1) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.active cycles found

/-- Invert a selected loop edge, match the same source slot, and transport all
other stable footprints and their cycling phases. -/
theorem match_selected {m : Model} {framedRel : List Footprint → Pool → Pool → Prop}
    {loops : Layout} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {loop : Site} {spawned : List Source.Expr}
    {programT programS : Program}
    (tables : Tables {m with targetProgram := programT, sourceProgram := programS} loops)
    (found : loops.at j = some loop)
    (transport : FrameTransport m framedRel) (policy : Policy m fs)
    (framed : framedRel fs (view loops plans t) (view loops plans s))
    (cycles : Loops loops fs plans t s) (actual : Step programT t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step programS s (j + 1) [] s' ∧
        framedRel fs (view loops plans t') (view loops plans s') ∧
        Loops loops fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.match_selected tables found transport policy framed cycles actual

/-- Match a physical selection while preserving loop slots, the tree
certificates, and the total remaining birth budget. -/
theorem ranked_match_step {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.Operations m primary framedRel) (tables : Tables (installed m primary) loops)
    (separate : loops.at primary.peer = none) (policy : Policy m fs)
    (rel : Spin.Tree.MultiLoop.Related m primary loops framedRel fs plans t s)
    (safe : Finite.Safe (installed m primary).sourceProgram s)
    (actual : Step (installed m primary).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m primary).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Spin.Tree.MultiLoop.Related m primary loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.ranked_match_step ops tables separate policy rel safe actual

/-- The original loop stays live in both actual pools. -/
theorem primary_active {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (separate : loops.at primary.peer = none) (rel : Spin.Tree.MultiLoop.Related m primary loops framedRel fs plans t s) :
    activeAt t (primary.peer + 1) ∧ activeAt s (primary.peer + 1) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.primary_active separate rel

/-- Use the existing growing-pool fair reblocking theorem with all
source activity, including the loops, on the original pools. -/
theorem adequacy_for {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} (ops : Spin.Tree.Operations m primary framedRel) (tables : Tables (installed m primary) loops)
    (separate : loops.at primary.peer = none) (policy : Policy m fs)
    (rel : Spin.Tree.MultiLoop.Related m primary loops framedRel fs plans t s) (safe : Finite.Safe (installed m primary).sourceProgram s) :
    Adequacy m primary loops framedRel plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.adequacy_for ops tables separate policy rel safe

/-- Construct literal protected entry with the existing checked initializer.
The extra parked slots do not change the incoming states or slot zero. -/
theorem protected_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {primary : Spin.Site} {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeers rel primary fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ Programs m borrow reads ∧
        Spin.Tree.MultiLoop.Related m primary loops (PositionedFrames (installed m primary) borrow reads) fs plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.protected_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise

/-- Lift the protected caller and all certified tree peers and loops
from the literal InitCall pools under actual reachable source safety. -/
theorem protected_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {primary : Spin.Site} {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeers rel primary fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (separate : loops.at primary.peer = none)
    (tables : ∀ {j loop}, loops.at j = some loop →
      Readers.Loop.install programT primary.place primary.targetValue loop.name = some (loop.fn loop.targetValue) ∧
      Readers.Loop.install programS primary.place primary.sourceValue loop.name = some (loop.fn loop.sourceValue) ∧
      rel loop.targetValue loop.sourceValue)
    (values : rel primary.targetValue primary.sourceValue)
    (safe : Finite.Safe (Readers.Loop.install programS primary.place primary.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m primary loops (PositionedFrames (installed m primary) borrow reads) plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.protected_literal_adequacy related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise separate tables values safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
