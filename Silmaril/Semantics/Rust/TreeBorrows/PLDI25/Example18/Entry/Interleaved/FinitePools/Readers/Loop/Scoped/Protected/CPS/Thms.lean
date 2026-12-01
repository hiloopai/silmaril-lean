module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Regression

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn call)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (model initial)
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (StablePermit)
open PhaseScheduler.Peer.Adapter (MatchesSchedule)
open Concurrent (PoolSafe PoolSteps)

/-- Match every actual target reduction at a certified CPS residual. -/
theorem advance {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} {eT eS : Source.Expr} (programs : Programs m plan reads)
    (phase : Local m plan reads t s) (runT : t.1 = .inl eT) (runS : s.1 = .inl eS) :
    Advance m plan reads t.2 s.2 eT eS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.advance
    programs phase runT runS

/-- Use the checked CPS residuals as a physical caller of the existing fixed-pool scheduler. -/
theorem physical_caller {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} (programs : Programs m plan reads) :
    PhysicalCallerFor m (Phase m plan reads) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away plan) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.caller
    programs

/-- Replay every incoming site through the checked literal aliased entry. -/
theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow view owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → Away plan p)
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
      Policy m footprints ∧ Programs m plan reads ∧
        Related m plan reads spin v w footprints target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.literal_related
    related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG
    sites readApart stores otherBlocks zero frames publicPeers storesApart pairwise

/-- Replay an actual target schedule from physical source safety. -/
theorem match_steps {m : Model} {reads : Sparse.Place → Prop} {plan : List ScopeSite} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source last : Pool} {schedule : List Nat}
    (programs : Programs m plan reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : CPS.PeerSites plan footprints)
    (related : Related m plan reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source)
    (run : PoolSteps (Scheduled.Step m.targetProgram) target schedule last) :
    ∃ matched after, PoolSteps (Scheduled.Step m.sourceProgram) source matched after ∧
      Related m plan reads spin v w footprints last after ∧ MatchesSchedule schedule matched :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.match_steps
    programs loop policy permitted related safe run

/-- Transfer target safety, matching returns and fair divergence for a related fixed pool. -/
theorem scheduler_adequacy {m : Model} {reads : Sparse.Place → Prop} {plan : List ScopeSite} {spin : Sparse.Place}
    {v w : Sparse.Scalar} {footprints : List Footprint} {target source : Pool}
    (programs : Programs m plan reads) (loop : Tables m spin v w) (policy : Policy m footprints)
    (permitted : CPS.PeerSites plan footprints)
    (related : Related m plan reads spin v w footprints target source)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) source) :
    Aliases.Adequacy m target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.scheduler_adequacy
    programs loop policy permitted related safe

/-- Transfer the observations from literal aliased InitCall for any finite certified plan. -/
theorem init_call_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    {footprints : List Footprint} {peersT peersS : List Thread}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow view owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s)
    (readApart : ∀ p, reads p → Away plan p)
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
    (permitted : CPS.PeerSites plan footprints)
    (spinT : programT "spin" = some (fn spin v))
    (spinS : programS "spin" = some (fn spin w)) (spinValues : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      Aliases.Adequacy m (pool (initial t loc old argFT argGT true) peersT)
        (pool (initial s loc old argFS argGS false) peersS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.init_call_adequacy
    related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG
    sites readApart stores otherBlocks zero frames publicPeers storesApart pairwise permitted spinT spinS spinValues safe

/-- Check the three-scope literal entry, looping peer write, and complete unwind. -/
theorem three_scope_entry {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {p : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow view owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block)) (depth : plan.length = 3)
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Nested.HelperBodies
      programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s) (readApart : ∀ q, reads q → Away plan q)
    (stores : ∀ q, allowed q → Callee.PublicStore view owners loc t s q)
    (otherBlocks : ∀ q, allowed q → q.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (permitT : StablePermit p t) (permitS : StablePermit p s)
    (visible : p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location)
    (storesApart : ∀ q, allowed q → p.location.1 ≠ q.location.1) (apart : Away plan p)
    (spinT : programT "spin" = some (fn p v)) (spinS : programS "spin" = some (fn p w)) (values : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) [.inl call])) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      ThreeScopeTrace m plan reads p v w (pool (initial t loc old argFT argGT true) [.inl call])
        (pool (initial s loc old argFS argGS false) [.inl call]) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.three_scope_entry
    related wfT wfS rootT rootS publicByte bounds incoming distinct depth bodyF helpers bodyG
    sites readApart stores otherBlocks zero permitT permitS visible storesApart apart spinT spinS values safe

/-- Use the same physical CPS caller with a certified ordinary nested call in the active callee. -/
theorem physical_callerAt {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool} (programs : ProgramsAt m plan reads depth) :
    PhysicalCallerFor m (PhaseAt m plan reads depth) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away plan) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.caller
    programs

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
