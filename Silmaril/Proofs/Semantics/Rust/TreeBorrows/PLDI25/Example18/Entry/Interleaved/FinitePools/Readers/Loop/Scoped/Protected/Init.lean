module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Scheduled (model initial)
open Callee.Read.Scoped.Protected (Site)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule roundSchedule)
open Concurrent (PoolSafe ScheduledRun)

theorem literal_frames {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (site : IncomingSite borrow view owners loc allowed t s)
    (sites : ReadSites reads view owners loc t s)
    (stores : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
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
      Allocation.FreshBlock s.heap block ∧ Policy m footprints ∧ (∀ p, allowed p → PhaseScheduler.Peer.Separate m p) ∧
      ∃ atFT atFS,
        Interleaved.Prefix m.targetProgram m.loc.1 m.cell.location.1 12 (initial t loc old argFT argGT true)
          (PhaseScheduler.entryT m atFT) ∧
        Interleaved.Prefix m.sourceProgram m.loc.1 m.cell.location.1 12 (initial s loc old argFS argGS false)
          (PhaseScheduler.entryS m atFS) ∧ Before m borrow reads atFT atFS := by
  obtain ⟨block, fresh, policy, separate, atFT, atFS, preT, preS, held, bounded⟩ :=
    Bodies.literal_frames (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds sites sites stores otherBlocks
      frames publicPeers storesApart pairwise
  let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
  let place : Sparse.Place := ⟨borrow.location, borrow.old, 1⟩
  have away := Nat.ne_of_lt (fresh.above borrow.location site.allocated)
  have allocatedT := (related.heapDomain borrow.location).symm.trans site.allocated
  obtain ⟨_, heapT⟩ := Option.isSome_iff_exists.mp allocatedT
  obtain ⟨_, heapS⟩ := Option.isSome_iff_exists.mp site.allocated
  have keptT := (Interleaved.Access.transport (p := place) (v := .poison) site.outside away heapT preT).2
  have keptS := (Interleaved.Access.transport (p := place) (v := .poison) site.outside away heapS preS).2
  have heapKept : atFS.heap borrow.location = s.heap borrow.location := keptS.heap
  have entrySite : Site m borrow.location borrow.old borrow.root atFT atFS :=
    ⟨site.outside, away, Interleaved.Client.entry_public away site.outside site.publicByte,
      by rw [heapKept]; exact site.allocated,
      keptT.tree.trans site.target, keptS.tree.trans site.source, site.tag, site.storesApart⟩
  exact ⟨block, fresh, policy, separate, atFT, atFS, preT, preS, held, entrySite, bounded⟩

theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (site : IncomingSite borrow view owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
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
      Policy m footprints ∧ Programs m borrow reads ∧
        Related m borrow reads spin v w footprints target source := by
  obtain ⟨block, _, policy, separate, _, _, preT, preS, held⟩ :=
    literal_frames (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds site sites stores otherBlocks frames publicPeers storesApart pairwise
  exact ⟨block, policy, ⟨bodyF, bodyH, bodyG, readApart, separate, zero⟩,
    _, _, rfl, rfl, frames, .inl ⟨11, .pair preT preS (.inl (.dispatch held))⟩⟩

@[expose] def simulation (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (spin : Sparse.Place) (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysicalFor m (Peers m.scalarRel spin v w) (Phase m borrow reads) (fun _ => True) footprints
    (ready := fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (by exact Loop.machine loop) (by exact Scoped.physical_admission) (by exact caller programs) policy permitted

theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {borrow : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints)
    (related : Related m borrow reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source := by
  let sim := simulation m borrow reads spin v w footprints programs loop policy permitted
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨schedule, reached, steps, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨value, found, observed⟩ := returnsUsing (grammar := fun _ => True) (footprints := footprints)
    (Loop.machine loop) (caller programs).returned final result
  exact ⟨schedule, reached, value, aligned, steps, found, observed⟩

theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (site : IncomingSite borrow view owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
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

theorem match_fair_rounds {m : Model} {reads : Sparse.Place → Prop} {borrow : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m borrow reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : PeerSites borrow footprints)
    (related : Related m borrow reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : ScheduledRun (Scheduled.Step m.targetProgram) target) (fair : run.Fair) :
    ∃ sourceRun : ScheduledRun (Scheduled.Step m.sourceProgram) source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, Related m borrow reads spin v w footprints (run.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n) := by
  let sim := simulation m borrow reads spin v w footprints programs loop policy permitted
  apply sim.matchFairRounds _ related safe run fair
  intro _ _ _ _ _ linked atT atS
  obtain ⟨_, found, _⟩ := returnsUsing (grammar := fun _ => True) (footprints := footprints)
    (Loop.machine loop) (caller programs).returned linked atT
  rw [found] at atS
  cases atS

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
