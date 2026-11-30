module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow IncomingSite)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Scheduled (model initial)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (PoolSimulation Observes MatchesSchedule)
open Concurrent (PoolSafe PoolSteps)

theorem entry_site {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s atFT atFS : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {argFT argFS argGT argGS : Source.Result} {block : Block}
    (related : StateRel rel view owners t s) (fresh : Allocation.FreshBlock s.heap block)
    (site : IncomingSite borrow view owners loc allowed t s)
    (preT : Interleaved.Prefix programT loc.1 block 12 (initial t loc old argFT argGT true)
      (PhaseScheduler.entryT (model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS) atFT))
    (preS : Interleaved.Prefix programS loc.1 block 12 (initial s loc old argFS argGS false)
      (PhaseScheduler.entryS (model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS) atFS)) :
    reborrowSite borrow (model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS) atFT atFS := by
  let place : Sparse.Place := ⟨borrow.location, borrow.old, 1⟩
  have away := Nat.ne_of_lt (fresh.above borrow.location site.allocated)
  have allocatedT := (related.heapDomain borrow.location).symm.trans site.allocated
  obtain ⟨_, heapT⟩ := Option.isSome_iff_exists.mp allocatedT
  obtain ⟨_, heapS⟩ := Option.isSome_iff_exists.mp site.allocated
  have keptT := (Interleaved.Access.transport (p := place) (v := .poison) site.outside away heapT preT).2
  have keptS := (Interleaved.Access.transport (p := place) (v := .poison) site.outside away heapS preS).2
  have heapKept : atFS.heap borrow.location = s.heap borrow.location := keptS.heap
  exact ⟨site.outside, away, Interleaved.Client.entry_public away site.outside site.publicByte,
    by rw [heapKept]; exact site.allocated,
    keptT.tree.trans site.target, keptS.tree.trans site.source, site.tag, site.storesApart⟩

theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {outer inner : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (outerSite : IncomingSite outer view owners loc allowed t s)
    (innerSite : IncomingSite inner view owners loc allowed t s)
    (apart : inner.location.1 ≠ outer.location.1)
    (bodyF : EntryBodies programT programS argFT argFS inner)
    (bodyOuter : HelperBodies programT programS "hOuter" outer)
    (bodyInner : HelperBodies programT programS "hInner" inner)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → Away outer inner p)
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
      Policy m footprints ∧ Programs m outer inner reads ∧
        Related m outer inner reads spin v w footprints target source := by
  obtain ⟨block, fresh, policy, separate, atFT, atFS, preT, preS, held, bounded⟩ :=
    Bodies.literal_frames (programT := programT) (programS := programS)
      related wfT wfS rootT rootS publicByte bounds sites sites stores otherBlocks
      frames publicPeers storesApart pairwise

  have outerAtF := entry_site related fresh outerSite preT preS
  have innerAtF := entry_site related fresh innerSite preT preS
  exact ⟨block, policy, ⟨bodyF, bodyOuter, bodyInner, bodyG, apart, readApart, separate, zero⟩,
    _, _, rfl, rfl, frames, .inl ⟨11, .pair preT preS (.inl (.dispatch ⟨⟨held, outerAtF, bounded⟩, innerAtF⟩))⟩⟩

@[expose] def simulation (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (spin : Sparse.Place) (v w : Sparse.Scalar) (footprints : List Footprint)
    (programs : Programs m outer inner reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.PeerSites outer inner footprints) :
    PoolSimulation (Scheduled.Step m.targetProgram) (Scheduled.Step m.sourceProgram) (Observes m) :=
  simulationPhysicalFor m (Peers m.scalarRel spin v w) (Phase m outer inner reads) (fun _ => True) footprints
    (ready := fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (by exact Loop.machine loop) (by exact Scoped.physical_admission) (by exact caller programs) policy permitted

theorem match_steps {m : Model} {reads : Sparse.Place → Prop} {outer inner : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source last : Pool} {schedule : List Nat}
    (programs : Programs m outer inner reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.PeerSites outer inner footprints)
    (related : Related m outer inner reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : PoolSteps (Scheduled.Step m.targetProgram) target schedule last) :
    ∃ matched after, PoolSteps (Scheduled.Step m.sourceProgram) source matched after ∧
      Related m outer inner reads spin v w footprints last after ∧ MatchesSchedule schedule matched := by
  let sim := simulation m outer inner reads spin v w footprints programs loop policy permitted
  obtain ⟨matched, after, steps, linked, aligned, _⟩ := sim.matchSteps related safe run
  exact ⟨matched, after, steps, linked, aligned⟩

theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {outer inner : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m outer inner reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.PeerSites outer inner footprints)
    (related : Related m outer inner reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source := by
  let sim := simulation m outer inner reads spin v w footprints programs loop policy permitted
  refine ⟨sim.targetSafe related safe, ?_, sim.matchFairDivergence related safe⟩
  intro _ _ _ _ run result
  obtain ⟨schedule, reached, steps, final, aligned, _⟩ := sim.matchSteps related safe run
  obtain ⟨value, found, observed⟩ := returnsUsing (grammar := fun _ => True) (footprints := footprints)
    (Loop.machine loop) (caller programs).returned final result
  exact ⟨schedule, reached, value, aligned, steps, found, observed⟩

theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {outer inner : Reborrow}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (outerSite : IncomingSite outer view owners loc allowed t s)
    (innerSite : IncomingSite inner view owners loc allowed t s)
    (apart : inner.location.1 ≠ outer.location.1)
    (bodyF : EntryBodies programT programS argFT argFS inner)
    (bodyOuter : HelperBodies programT programS "hOuter" outer)
    (bodyInner : HelperBodies programT programS "hInner" inner)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → Away outer inner p)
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
    (permitted : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.PeerSites outer inner footprints)
    (spinT : programT "spin" = some (fn spin v))
    (spinS : programS "spin" = some (fn spin w)) (spinValues : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Aliases.Adequacy m (pool (initial t loc old argFT argGT true) peersT)
        (pool (initial s loc old argFS argGS false) peersS) := by
  obtain ⟨block, policy, programs, linked⟩ :=
    literal_related related wfT wfS rootT rootS publicByte bounds outerSite innerSite apart bodyF bodyOuter bodyInner bodyG
      sites readApart stores otherBlocks zero
    frames publicPeers storesApart pairwise
  exact ⟨block, scheduler_adequacy programs ⟨spinT, spinS, spinValues⟩ policy permitted linked safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
