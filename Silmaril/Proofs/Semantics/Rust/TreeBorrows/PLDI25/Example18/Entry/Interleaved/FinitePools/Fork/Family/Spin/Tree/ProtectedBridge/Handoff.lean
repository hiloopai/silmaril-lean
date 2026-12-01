module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.CallerEntry
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Caller
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps StablePermit Unprotected)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open OpenCall (overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (Caller)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (entry_position_of_prefix caller_with_entry caller_step_other caller_run_other)

theorem position_of_prefix {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (pre : PrefixPairFor m (Phase m borrow reads) n t s) :
    Position m borrow reads t s :=
  entry_position_of_prefix pre

theorem finish_entry {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {mt ms : Thread} {n : Nat}
    (atT : t.threads[0]? = some mt) (atS : s.threads[0]? = some ms)
    (pre : PrefixPairFor m (Phase m borrow reads) n (mt, t.state) (ms, s.state)) :
    ∃ t' s', Finite.Steps m.targetProgram t (List.replicate n 0) t' ∧
      Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Phase m borrow reads) t' s' ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.finish_entry atT atS pre

private theorem slot_zero_length {t t' : Pool} {a a' : Thread}
    (found : t.threads[0]? = some a) (found' : t'.threads[0]? = some a')
    (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]?) :
    t'.threads.length = t.threads.length := by
  cases ht : t.threads with
  | nil => simp [ht] at found
  | cons hd tl =>
    cases ht' : t'.threads with
    | nil => simp [ht'] at found'
    | cons hd' tl' =>
      have eq : tl' = tl := by
        apply List.ext_getElem?
        intro i
        simpa only [ht, ht', List.getElem?_cons_succ] using other (i + 1) (Nat.succ_ne_zero _)
      simp only [eq, List.length_cons]

theorem caller_of_replay {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (machine : PhysicalCallerFor m phase
      (fun s => Concurrent.PoolSafe (Scheduled.Step m.sourceProgram) (PhaseScheduler.runtimePool s)) admit)
    (replay : ∀ {t s}, phase t s → ReplayNoFork m.sourceProgram s) :
    Caller m phase admit where
  progress := by
    intro t s e before safe found
    have ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state) := by
      obtain ⟨_, _, _, lookup, paired⟩ := before
      exact fun _ atS => Option.some.inj (lookup.symm.trans atS) ▸ replay paired
    exact caller_progress machine before safe ordinary found
  step := by
    intro t s t' spawned before safe actual
    have ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state) := by
      obtain ⟨_, _, _, lookup, paired⟩ := before
      exact fun _ atS => Option.some.inj (lookup.symm.trans atS) ▸ replay paired
    obtain ⟨empty, n, s', run, after, rank, others, frame⟩ := caller_step machine before safe ordinary actual
    have length : s'.threads.length = s.threads.length := by
      obtain ⟨_, _, _, atS, _⟩ := before
      obtain ⟨_, _, _, atS', _⟩ := after
      exact slot_zero_length atS atS' (fun i apart => (others i apart).2)
    exact ⟨empty, n, s', run, after, length, rank, fun p site policy pt ps =>
      frame p site policy pt.unprotected ps.unprotected⟩
  overwrite := by
    intro t s p v w before site policy pt ps values
    obtain ⟨_, byteT⟩ := pt.allocated
    obtain ⟨_, byteS⟩ := ps.allocated
    exact machine.overwrite site policy values byteT byteS before
  returned := fun before found => ⟨_, caller_returns machine before found⟩

theorem protected_caller {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) :
    Caller m (Position m borrow reads) (fun p => p.location.1 ≠ borrow.location.1) :=
  caller_with_entry (caller_of_replay (physical_caller programs) (phase_replay_no_fork programs))

theorem positioned_progress {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {e : Source.Expr} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  (protected_caller programs).progress position safe running

theorem positioned_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {spawned : List Source.Expr} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (safe : Finite.Safe m.sourceProgram s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → PhaseScheduler.Peer.Policy m p →
        StablePermit p t.state → StablePermit p s.state → Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨rfl, n, s', run, after, length, rank, frame⟩ := (protected_caller programs).step position safe actual
  exact ⟨rfl, n, s', run, after, rank,
    fun i apart => ⟨(caller_step_other actual).2 i apart, caller_run_other run length i apart⟩, frame⟩

theorem positioned_effect {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {ts ss : Thread} {t s t' s' : Sparse.State} {footprint : Footprint}
    (programs : Programs m borrow reads)
    (policy : ∀ p ∈ footprint, PhaseScheduler.Peer.Policy m p ∧ p.location.1 ≠ borrow.location.1)
    (pt : Permits footprint t) (ps : Permits footprint s)
    (position : Position m borrow reads (ts, t) (ss, s))
    (effect : PeerEffect m.scalarRel footprint t s t' s') :
    Position m borrow reads (ts, t') (ss, s') := by
  cases effect with
  | idle => exact position
  | @store v w p member values =>
    exact (protected_caller programs).overwrite position (policy p member).2 (policy p member).1
      (pt p member) (ps p member) values

theorem positioned_returns {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {v : Source.Result} (programs : Programs m borrow reads)
    (position : AtCaller (Position m borrow reads) t s) (returned : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) := by
  obtain ⟨w, lookup, obs⟩ := (protected_caller programs).returned position returned
  have value : w = .val [] := obs.2.1
  subst w
  exact ⟨lookup, obs⟩

theorem positioned_peer_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {footprint : Footprint} {spawned : List Source.Expr}
    (programs : Programs m borrow reads) (policy : Policy m fs) (sites : PeerSites borrow fs)
    (position : AtCaller (Position m borrow reads) t s) (frames : Frames m.scalarRel fs t s)
    (selected : fs[j]? = some footprint) (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
      AtCaller (Position m borrow reads) t' s' ∧ Frames m.scalarRel fs t' s' ∧
      KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨a, b, atT, atS, paired, pt, ps⟩ := frames.atPeer selected
  obtain ⟨e, running⟩ := Finite.selected_lookup actual
  cases Option.some.inj (atT.symm.trans running)
  have machine : PeerMachine m (PeerRelated m.scalarRel) := finite_machine
  have noFork := Finite.empty_of_ready atT (machine.progress pt paired) actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run lookup edge =>
    cases Option.some.inj (atT.symm.trans lookup)
    obtain ⟨nextS, stateS, runS, related, effect⟩ := machine.step paired pt ps edge
    cases runS with
    | cons source rest =>
      cases rest
      obtain ⟨updated, keeps⟩ := frame_peer_effect frames policy selected related effect
      obtain ⟨a, b, mainT, mainS, caller⟩ := position
      have unchanged := keeps.1 0 (Nat.zero_ne_add_one j)
      have nextCaller := positioned_effect programs (fun p mem => ⟨policy.permit selected mem, sites selected mem⟩)
        pt ps caller effect
      exact ⟨rfl, _, empty_step_iff.mpr (.run atS source),
        ⟨a, b, unchanged.1.trans mainT, unchanged.2.trans mainS, nextCaller⟩, updated, keeps⟩

theorem installed_programs {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) (site : Family.Spin.Site) :
    Programs (Family.Spin.Entry.installed m site) borrow reads := by
  refine ⟨?_, ?_, ?_, programs.readSite, ?_, programs.zero⟩
  · simpa [Readers.Loop.Scoped.Protected.EntryBodies, Family.Spin.Entry.installed, Readers.Loop.install]
      using programs.f
  · simpa [Readers.Loop.Scoped.Protected.ChildBodies, Family.Spin.Entry.installed, Readers.Loop.install]
      using programs.h
  · rcases programs.g with flat | ⟨fnT, fnS, target, source, appliedT, appliedS⟩
    · exact .inl ⟨flat.installed, flat.related⟩
    · exact .inr ⟨fnT, fnS, target, source, appliedT, appliedS⟩
  · intro p admitted
    obtain ⟨pointerBlock, protectedBlock, publicByte⟩ := programs.storeSite p admitted
    exact ⟨pointerBlock, protectedBlock, publicByte⟩

theorem view_position {phase : Slot → Slot → Prop} (site : Family.Spin.Site)
    (plans : Family.Spin.Tree.Plans) (t s : Pool) :
    AtCaller phase (Family.Spin.Tree.view site plans t) (Family.Spin.Tree.view site plans s) ↔
      AtCaller phase t s := by
  have atZero (p : Pool) : (Family.Spin.Tree.view site plans p).threads[0]? = p.threads[0]? := by
    rw [Family.Spin.Tree.view, Family.mask_visible _ rfl]
    exact List.getElem?_set_ne (Nat.succ_ne_zero _)
  simp only [AtCaller, Family.Spin.Tree.Caller.At, atZero]
  rfl

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
