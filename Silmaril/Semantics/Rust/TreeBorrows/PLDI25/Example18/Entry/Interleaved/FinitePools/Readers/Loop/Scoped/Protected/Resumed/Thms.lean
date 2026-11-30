module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed

open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow IncomingSite PeerSites)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (model initial)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes)
open Concurrent (PoolSafe)

/-- Every actual target edge of the resumed caller has the checked
physical successor and one selected source edge. -/
theorem advance {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m path borrow reads)
    (phase : Local m path borrow reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m path borrow reads t.2 s.2 eT eS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.advance
    programs phase runT runS

/-- The literal aliased entry builds the parent frame and replays the
public child site through allocation and parent retag. -/
theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {path : Path} {borrow : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (site : IncomingSite borrow view owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS path borrow)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (storesApart : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m footprints ∧ Programs m path borrow reads ∧
        Related m path borrow reads spin v w footprints target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.literal_related
    related wfT wfS rootT rootS publicByte bounds site bodyF bodyH bodyG sites readApart
    stores otherBlocks zero frames publicPeers storesApart pairwise

/-- The fixed-pool simulation obtains child-block disjointness from each
selected footprint and reuses the physical caller scheduler. -/
@[expose] def simulation (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (spin : Sparse.Place) (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m path borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysicalFor m (Peers m.scalarRel spin v w) (Phase m path borrow reads) (fun _ => True) footprints
    (ready := fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.machine loop)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.physical_admission)
    (by exact Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.caller programs)
    policy permitted

/-- Source pool safety transfers safety, returns and fair divergence. -/
theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {path : Path} {borrow : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m path borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints)
    (related : Related m path borrow reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.scheduler_adequacy
    programs loop policy permitted related safe

/-- Physical source safety at literal InitCall suffices for safety, matched
returns, and fair divergence with a same-block copy after actual child close. -/
theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {path : Path} {borrow : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (site : IncomingSite borrow view owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS path borrow)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (frames : FramesFor (Peers rel spin v w) footprints (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {q : Sparse.Place}, q ∈ footprint → q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location)
    (storesApart : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, footprints[i]? = some left →
      footprints[j]? = some right → i ≠ j →
      ∀ {q r : Sparse.Place}, q ∈ left → r ∈ right → q.location.1 ≠ r.location.1)
    (permitted : PeerSites borrow footprints)
    (spinT : programT "spin" = some (fn spin v))
    (spinS : programS "spin" = some (fn spin w)) (spinValues : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Aliases.Adequacy m (pool (initial t loc old argFT argGT true) peersT)
        (pool (initial s loc old argFS argGS false) peersS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds site bodyF bodyH bodyG sites readApart
    stores otherBlocks zero frames publicPeers storesApart pairwise permitted spinT spinS spinValues safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
