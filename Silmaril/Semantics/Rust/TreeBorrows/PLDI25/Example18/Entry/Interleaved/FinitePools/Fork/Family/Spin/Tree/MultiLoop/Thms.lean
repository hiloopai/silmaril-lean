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
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (FrameTransport)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (PositionedFrames)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow IncomingSite EntryBodies ChildBodies)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (StablePermit)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program overwrite)

/-- Dispatch the certified script on the physical runtime. -/
theorem dispatch {program : Program} {loop : Site} {target : Bool}
    (installed : program loop.name = some (loop.fn target)) (s : Sparse.State) :
    Scheduled.Step program s loop.call (.inl (loop.body target)) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.dispatch installed s

/-- Take the next concrete store in the residual script. -/
theorem store {program : Program} {loop : Site} {target : Bool}
    {op : Store} {rest : List Store} {s : Sparse.State} (permit : StablePermit op.place s) :
    Scheduled.Step program s (loop.code target (op :: rest)) (.inl (loop.discard target rest))
      (overwrite s op.place.location (op.value target)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.store permit

/-- Discard the store result and continue with the same residual script. -/
theorem bind {program : Program} (loop : Site) (target : Bool) (rest : List Store) (s : Sparse.State) :
    Scheduled.Step program s (loop.discard target rest) (.inl (loop.code target rest)) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.bind loop target rest s

theorem cycle_at {loop : Site} {t s : Option Thread} (cycle : Cycling loop t s) :
    ∃ e f, t = some (.inl e) ∧ s = some (.inl f) ∧ Cycling loop (some (.inl e)) (some (.inl f)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.cycle_at cycle

theorem cycle_progress {m : Model} {loops : Layout} {j : Nat} {loop : Site}
    {t : Sparse.State} {e : Source.Expr} {source : Thread}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (permit : Permits loop.footprint t) (cycle : Cycling loop (some (.inl e)) (some source)) :
    Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Reducible (Scheduled.Step m.targetProgram) t e :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.cycle_progress tables found permit cycle

theorem cycle_step {m : Model} {loops : Layout} {j : Nat} {loop : Site} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (tables : Tables m loops) (found : loops.at j = some loop)
    (pt : Permits loop.footprint t) (ps : Permits loop.footprint s)
    (cycle : Cycling loop (some (.inl e)) (some source))
    (actual : Scheduled.Step m.targetProgram t e next t') :
    ∃ eS nextS s', source = .inl eS ∧ Scheduled.Step m.sourceProgram s eS nextS s' ∧
      Cycling loop (some next) (some nextS) ∧ PeerEffect m.scalarRel loop.footprint t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.cycle_step tables found pt ps cycle actual

/-- Every certified loop slot is live on both physical pools. -/
theorem active {loops : Layout} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {j : Nat} {loop : Site} (cycles : Loops loops fs plans t s) (found : loops.at j = some loop) :
    activeAt t (j + 1) ∧ activeAt s (j + 1) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.active cycles found

/-- A certified cyclic slot is selectable on the physical target pool. -/
theorem progress {m : Model} {loops : Layout} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {j : Nat} {loop : Site} (tables : Tables m loops) (found : loops.at j = some loop)
    (cycles : Loops loops fs plans t s) (frames : Frames m.scalarRel fs (view loops plans t) (view loops plans s)) :
    ∃ next, Step m.targetProgram t (j + 1) [] next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.progress
    tables found cycles frames

/-- Invert a selected script edge, match the same source slot, and transport all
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
theorem ranked_match_step {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.OperationsFor m none framedRel) (tables : Tables m loops)
    (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s)
    (safe : Finite.Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.ranked_match_step ops tables policy rel safe actual

/-- Use the existing growing-pool fair reblocking theorem with all
source activity, including the loops, on the original pools. -/
theorem adequacy_for {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} (ops : Spin.Tree.OperationsFor m none framedRel) (tables : Tables m loops)
    (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s) (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops framedRel plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.adequacy_for ops tables policy rel safe

/-- Assemble the incoming tree and cyclic slots around a caller-local initialization proof. -/
theorem initial_related {m : Model} {loops : Layout} {phase : PhaseScheduler.Slot → PhaseScheduler.Slot → Prop}
    {admit : Sparse.Place → Prop} {heapView : HeapletView} {owners : CallMap}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (peers : Spin.Tree.InitialPeersFor m.scalarRel none fs plans (park loops t) (park loops s))
    (cycles : Loops loops fs plans t s) (boundT : loops.length + 1 ≤ t.threads.length)
    (boundS : loops.length + 1 ≤ s.threads.length)
    (caller : Spin.Tree.Caller.At phase t s) (sites : Spin.Tree.AdmittedSites admit fs)
    (heaps : StateRel m.scalarRel heapView owners t.state s.state)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      ¬ heapView.privateAt owners p.location) :
    Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.initial_related
    peers cycles boundT boundS caller sites heaps publicPeers

/-- Run the physical growing scheduler with only the slot-zero caller obligations. -/
theorem caller_adequacy {m : Model} {loops : Layout} {phase : PhaseScheduler.Slot → PhaseScheduler.Slot → Prop}
    {admit : Sparse.Place → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (caller : Spin.Tree.Caller m phase admit) (tables : Tables m loops) (policy : Policy m fs)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops (Spin.Tree.CallerFrames m phase admit) plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.caller_adequacy
    caller tables policy related safe

/-- Construct literal protected entry with the existing checked initializer.
The parked loop slots do not change the incoming states or slot zero. -/
theorem protected_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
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
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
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
        Spin.Tree.MultiLoop.Related m loops (PositionedFrames m borrow reads) fs plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.protected_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise

/-- Lift the protected caller and all certified tree peers and loops
from the literal InitCall pools under actual reachable source safety. -/
theorem protected_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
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
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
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
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧
      programS loop.name = some (loop.fn false) ∧
      loop.Certified rel)
    (safe : Finite.Safe programS
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m loops (PositionedFrames m borrow reads) plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.protected_literal_adequacy related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise tables safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
