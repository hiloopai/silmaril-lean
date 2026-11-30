module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Steps

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow IncomingSite)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (model initial)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer.Adapter (MatchesSchedule)
open Concurrent (PoolSafe PoolSteps)

/-- Match every nested caller edge with one source edge in the physical runtime. -/
theorem advance {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m outer inner reads)
    (phase : Local m outer inner reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m outer inner reads t.2 s.2 eT eS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.advance programs phase runT runS

/-- Carry the nested residuals and peer-write frames into the existing activation and suffix. -/
theorem physical_caller {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop} (programs : Programs m outer inner reads) :
    PhysicalCallerFor m (Phase m outer inner reads) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away outer inner) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.caller programs

/-- Replay both singleton sites through the actual twelve-step aliased entry. -/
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
        Related m outer inner reads spin v w footprints target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.literal_related
    related wfT wfS rootT rootS publicByte bounds outerSite innerSite apart bodyF bodyOuter bodyInner bodyG
    sites readApart stores otherBlocks zero frames publicPeers storesApart pairwise

/-- Replay an actual target schedule under physical source safety. -/
theorem match_steps {m : Model} {reads : Sparse.Place → Prop} {outer inner : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source last : Pool} {schedule : List Nat}
    (programs : Programs m outer inner reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : Nested.PeerSites outer inner footprints)
    (related : Related m outer inner reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : PoolSteps (Scheduled.Step m.targetProgram) target schedule last) :
    ∃ matched after, PoolSteps (Scheduled.Step m.sourceProgram) source matched after ∧
      Related m outer inner reads spin v w footprints last after ∧ MatchesSchedule schedule matched :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.match_steps programs loop policy permitted related safe run

/-- Transfer safety, return observations, and fair divergence for the fixed pool. -/
theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {outer inner : Reborrow} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m outer inner reads) (loop : Tables m spin v w) (policy : Policy m footprints) (permitted : Nested.PeerSites outer inner footprints)
    (related : Related m outer inner reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.scheduler_adequacy
    programs loop policy permitted related safe

/-- Physical source safety at literal InitCall suffices for the nested certified caller. -/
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
    (permitted : Nested.PeerSites outer inner footprints)
    (spinT : programT "spin" = some (fn spin v))
    (spinS : programS "spin" = some (fn spin w)) (spinValues : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Aliases.Adequacy m (pool (initial t loc old argFT argGT true) peersT)
        (pool (initial s loc old argFS argGS false) peersS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds outerSite innerSite apart bodyF bodyOuter bodyInner bodyG
    sites readApart stores otherBlocks zero frames publicPeers storesApart pairwise permitted spinT spinS spinValues safe

end Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
