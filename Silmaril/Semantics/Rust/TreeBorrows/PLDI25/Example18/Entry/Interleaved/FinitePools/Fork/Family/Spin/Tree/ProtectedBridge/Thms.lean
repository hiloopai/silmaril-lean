module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Handoff
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Growing

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot runtimePool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps Unprotected StablePermit)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent (PoolSafe)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow LiveFrame Local PeerSites IncomingSite EntryBodies ChildBodies Programs)

/-- The main slot and both shared states survive a selected peer birth.
The relation can carry the live protector, the read frame, and the
parent phase at its projected close state. -/
theorem caller_at_birth {phase : Slot → Slot → Prop} {program : OpenCall.Program}
    {t s t' s' : Pool} {j : Nat} {plan : Family.Plan}
    (caller : AtCaller phase t s) (birth : Family.Birth program (j + 1) plan t s t' s') :
    AtCaller phase t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_at_birth caller birth

/-- Invert the selected fork in the actual target pool and take the
certified source fork at the same peer slot. The footprint split and
slot-zero relation survive, with the child at the fresh physical index. -/
theorem match_certified_birth {m : Model} {phase : Slot → Slot → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {plan : Family.Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (cert : Family.Certified m fs j plan t s)
    (length : t.threads.length = s.threads.length) (caller : AtCaller phase t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Family.Birth m.sourceProgram (j + 1) plan t s t' s' ∧ AtCaller phase t' s' ∧
        t'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentT)) ∧
        s'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentS)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.match_certified_birth policy cert length caller actual

/-- Replay the caller on its original physical slot. Reachable growing
pool safety projects to ordinary singleton safety once caller replay
endpoints exclude an actual fork at the evaluation focus. -/
theorem project_caller_safe {program : OpenCall.Program} {s : Pool} {thread : Thread}
    (found : s.threads[0]? = some thread) (safe : Finite.Safe program s)
    (ordinary : ReplayNoFork program (thread, s.state)) :
    PoolSafe (Example18.Entry.Scheduled.Step program) (runtimePool (thread, s.state)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.project_caller_safe found safe ordinary

/-- The concrete child close on slot zero preserves every other
physical slot. The close restores the parent world and erases the
child owner and operational protector liveness. -/
theorem close_caller {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {child : CallId} {via : Sparse.NumericTag}
    (held : LiveFrame m borrow reads child via t.state s.state)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (atT : t.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFT)))
    (atS : s.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFS))) :
    ∃ t' s', Fork.Step m.targetProgram t 0 [] t' ∧ Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Local m borrow reads) t' s' ∧
      Callee.Read.Scoped.Protected.Released child t'.state s'.state ∧
      (Callee.Read.Scoped.Protected.ChildOwners m borrow.location borrow.old via child).erase child = m.owners ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.close_caller held readApart atT atS

/-- Lift caller progress to an actual non-spawning selection on slot zero. -/
theorem caller_progress {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {e : Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_progress machine caller safe ordinary running

/-- Lift the checked caller match to the original pools. Any omitted source
selection strictly decreases the physical slot-zero rank. -/
theorem caller_step {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s t' : Pool} {spawned : List Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller phase t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, site p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_step machine caller safe ordinary actual

/-- The protected local phases themselves exclude spawning and match each
selected physical caller edge with one actual source edge. The returned
frame facts cover every place outside the protected child block. -/
theorem protected_local_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {eT eS : Source.Expr} {spawned : List Source.Expr}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (atT : t.threads[0]? = some (.inl eT)) (atS : s.threads[0]? = some (.inl eS))
    (phase : Local m borrow reads (.inl eT, t.state) (.inl eS, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) t' s' ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.protected_local_step programs atT atS phase actual

/-- The fixed caller's return clause supplies the observation in the
actual shared states, including the published byte and parent call exit. -/
theorem caller_returns {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {v : Source.Result}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (found : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_returns machine caller found

/-- Every actual physical source step at admitted caller code has an empty
spawn list and preserves the code at the selected index. -/
theorem source_step_code {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {s s' : Pool} {i : Nat} {e : Source.Expr} {spawned : List Source.Expr}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (found : s.threads[i]? = some (.inl e))
    (code : CallerCode m true e) (step : Fork.Step m.sourceProgram s i spawned s') :
    spawned = [] ∧ ∀ {out}, s'.threads[i]? = some (.inl out) → CallerCode m true out :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.source_step_code programs found code step

/-- Close the source code invariant under every ordinary singleton replay. -/
theorem replay_no_fork {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {s : Slot}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (code : ∀ {e}, s.1 = .inl e → CallerCode m true e) :
    ReplayNoFork m.sourceProgram s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.replay_no_fork programs code

/-- The literal source entry belongs to the protected caller grammar. -/
theorem literal_source_code (m : Model) (old : Sparse.NumericTag) :
    CallerCode m true (Example18.Entry.Allocation.entryExpr (.pointer m.loc old) m.argFS m.argGS false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.literal_source_code m old

/-- Derive replay closure for every certified protected caller phase,
including activation, the certified g body, and cleanup. -/
theorem phase_replay_no_fork {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (phase : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads t s) :
    ReplayNoFork m.sourceProgram s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.phase_replay_no_fork programs phase

/-- The zero-length entry debt exposes the actual protected phase. -/
theorem position_of_prefix {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (pre : PrefixPairFor m (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) n t s) :
    Position m borrow reads t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.position_of_prefix pre

/-- Replay the checked literal entry on both original pools at slot zero. -/
theorem finish_entry {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {mt ms : Thread} {n : Nat}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) n (mt, t.state) (ms, s.state)) :
    ∃ t' s', Finite.Steps m.targetProgram t (List.replicate n 0) t' ∧
      Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) t' s' ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.finish_entry atT atS pre

/-- A live caller can step on the actual growing pool under physical
source safety. -/
theorem positioned_progress {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {e : Source.Expr} (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.positioned_progress programs position safe running

/-- Invert any actual slot-zero selection. Before handoff it matches one
source edge. Afterwards any omitted edge lowers the physical rank. -/
theorem positioned_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {spawned : List Source.Expr} (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → PhaseScheduler.Peer.Policy m p →
        StablePermit p t.state → StablePermit p s.state → Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.positioned_step programs position safe actual

/-- Transport a certified disjoint peer effect through both the literal
entry certificate and the protected caller phase. -/
theorem positioned_effect {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {ts ss : Thread} {t s t' s' : Sparse.State} {footprint : Footprint}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (policy : ∀ p ∈ footprint, PhaseScheduler.Peer.Policy m p ∧ p.location.1 ≠ borrow.location.1)
    (pt : Permits footprint t) (ps : Permits footprint s)
    (position : Position m borrow reads (ts, t) (ss, s))
    (effect : PeerEffect m.scalarRel footprint t s t' s') :
    Position m borrow reads (ts, t') (ss, s') :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.positioned_effect programs policy pt ps position effect

/-- The caller observation reads the actual published byte and ended
parent call at returned physical slot zero. -/
theorem positioned_returns {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {v : Source.Result} (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (returned : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.positioned_returns programs position returned

/-- Match an actual certified ordinary peer edge and preserve the
protected caller position, current footprint frames and other slots. -/
theorem positioned_peer_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {footprint : Footprint} {spawned : List Source.Expr}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (policy : Policy m fs) (sites : PeerSites borrow fs)
    (position : AtCaller (Position m borrow reads) t s) (frames : Frames m.scalarRel fs t s)
    (selected : fs[j]? = some footprint) (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ Frames m.scalarRel fs t' s' ∧
      KeepsOthers fs (j + 1) t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.positioned_peer_step programs policy sites position frames selected actual

/-- A certified protected program remains certified in the physical tree
after the disjoint loop is installed. -/
theorem installed_programs {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (site : Family.Spin.Site) :
    Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs (Family.Spin.Entry.installed m site) borrow reads :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.installed_programs programs site

/-- The finite tree view preserves the actual slot zero and shared states. -/
theorem view_position {phase : Slot → Slot → Prop} (site : Family.Spin.Site)
    (plans : Family.Spin.Tree.Plans) (t s : Pool) :
    AtCaller phase (Family.Spin.Tree.view site plans t) (Family.Spin.Tree.view site plans s) ↔
      AtCaller phase t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.view_position site plans t s

/-- The protected caller discharges the shared tree operations, including
physical readiness, ranked matching, and peer frame transport. -/
theorem growing_operations {m : Model} {site : Family.Spin.Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue) :
    Operations m site (PositionedFrames (Family.Spin.Entry.installed m site) borrow reads) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_operations programs values

/-- Lift the fixed-pool caller under a no-fork proof for each reachable source
singleton replay. Readiness comes from safety of the original pool. -/
theorem caller_of_replay {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (machine : PhysicalCallerFor m phase
      (fun s => Concurrent.PoolSafe (Scheduled.Step m.sourceProgram) (PhaseScheduler.runtimePool s)) admit)
    (replay : ∀ {t s}, phase t s → ReplayNoFork m.sourceProgram s) :
    Caller m phase admit :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.caller_of_replay machine replay

/-- Instantiate the slot-zero contract with the single-protector caller. -/
theorem protected_caller {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) :
    Caller m (Position m borrow reads) (fun p => p.location.1 ≠ borrow.location.1) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.protected_caller programs

/-- Supply the protected caller operations in the finite view, with optional legacy spin. -/
theorem growing_operations_in {m : Model} {site : Option Family.Spin.Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs (runtime m site) borrow reads)
    (tables : site.elim True (fun loop => Family.Spin.Tables (Family.Spin.Entry.installed m loop) loop)) :
    OperationsFor m site (PositionedFrames (runtime m site) borrow reads) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_operations_in programs tables

/-- Derive the protected position and pending plan frames from literal incoming state. -/
theorem growing_literal_related_in {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Option Family.Spin.Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeersFor rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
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
      Policy m fs ∧ Programs m borrow reads ∧ RelatedFor m (PositionedFrames (runtime m site) borrow reads) site fs plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_literal_related_in related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers publicPeers pairwise

/-- Safety, observations, and fair transfer on the actual growing pools
under reachable physical source safety. -/
theorem growing_adequacy {m : Model} {site : Family.Spin.Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue)
    (policy : Policy m fs) (rel : GrowingRelated m site borrow reads fs plans t s)
    (safe : Finite.Safe (Family.Spin.Entry.installed m site).sourceProgram s) :
    GrowingAdequacy m site borrow reads plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_adequacy programs values policy rel safe

/-- Build the protected caller position, fresh policy, and tree relation
from the incoming heaps and static certificates at literal InitCall. -/
theorem growing_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Family.Spin.Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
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
      Policy m fs ∧ Programs m borrow reads ∧ GrowingRelated m site borrow reads fs plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_literal_related
    related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG sites readApart stores otherBlocks zero peers publicPeers pairwise

/-- Safety, observations, and fair transfer from literal aliased InitCall
with an incoming protected child site and certified disjoint tree peers. -/
theorem growing_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Family.Spin.Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (values : rel site.targetValue site.sourceValue)
    (safe : Finite.Safe (Readers.Loop.install programS site.place site.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      GrowingAdequacy m site borrow reads plans target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.growing_literal_adequacy
    related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG sites readApart stores otherBlocks zero peers publicPeers pairwise values safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
