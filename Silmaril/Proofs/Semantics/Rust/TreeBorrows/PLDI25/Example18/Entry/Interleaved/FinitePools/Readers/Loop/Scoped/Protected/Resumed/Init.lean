module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow IncomingSite PeerSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Scheduled (model initial)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes)
open Concurrent (PoolSafe)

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
        Related m path borrow reads spin v w footprints target source := by
  obtain ⟨block, _, policy, separate, _, _, preT, preS, held⟩ :=
    Protected.literal_frames (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds site sites stores otherBlocks frames publicPeers storesApart pairwise
  exact ⟨block, policy, ⟨bodyF, bodyH, bodyG, readApart, separate, zero⟩,
    _, _, rfl, rfl, frames, .inl ⟨11, .pair preT preS (.inl (.dispatch held))⟩⟩

@[expose] def simulation (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (spin : Sparse.Place) (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m path borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysicalFor m (Peers m.scalarRel spin v w) (Phase m path borrow reads) (fun _ => True) footprints
    (ready := fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (by exact Loop.machine loop) (by exact Scoped.physical_admission) (by exact caller programs) policy permitted

theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {path : Path} {borrow : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m path borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints)
    (related : Related m path borrow reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source := by
  let sim := simulation m path borrow reads spin v w footprints programs loop policy permitted
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨schedule, reached, steps, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨value, found, observed⟩ := returnsUsing (grammar := fun _ => True) (footprints := footprints)
    (Loop.machine loop) (caller programs).returned final result
  exact ⟨schedule, reached, value, aligned, steps, found, observed⟩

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
        (pool (initial s loc old argFS argGS false) peersS) := by
  obtain ⟨block, policy, programs, linked⟩ :=
    literal_related related wfT wfS rootT rootS publicByte bounds site bodyF bodyH bodyG sites readApart stores otherBlocks zero
    frames publicPeers storesApart pairwise
  exact ⟨block, scheduler_adequacy programs ⟨spinT, spinS, spinValues⟩ policy permitted linked safe⟩


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
