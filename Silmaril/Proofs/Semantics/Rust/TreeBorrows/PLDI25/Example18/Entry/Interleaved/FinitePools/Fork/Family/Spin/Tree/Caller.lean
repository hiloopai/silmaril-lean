module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Cycling Tables)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps StablePermit)

private theorem runtime_policy {m : Model} {site : Option Site} {p : Sparse.Place}
    (policy : PhaseScheduler.Peer.Policy m p) : PhaseScheduler.Peer.Policy (runtime m site) p :=
  ⟨⟨policy.pointerBlock, policy.protectedBlock, policy.publicByte⟩, policy.callees⟩

theorem caller_at_append {phase : Slot → Slot → Prop} {t s : Pool} {j : Nat} {pt ps : Thread}
    {ct cs : List Source.Expr} (caller : Caller.At phase t s) :
    Caller.At phase (replaceAndAppend t (j + 1) pt t.state ct) (replaceAndAppend s (j + 1) ps s.state cs) := by
  obtain ⟨a, b, atT, atS, related⟩ := caller
  have lookup (p : Pool) (thread next : Thread) (spawned : List Source.Expr)
      (found : p.threads[0]? = some thread) :
      (replaceAndAppend p (j + 1) next p.state spawned).threads[0]? = some thread := by
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using bound),
      List.getElem?_set_ne (Nat.succ_ne_zero j)]
    exact found
  exact ⟨a, b, lookup t a pt ct atT, lookup s b ps cs atS, related⟩

theorem caller_frame_transport {m : Model} {site : Option Site} {phase : Slot → Slot → Prop}
    {admit : Sparse.Place → Prop} (caller : Caller (runtime m site) phase admit) :
    FrameTransport m (CallerFrames (runtime m site) phase admit) where
  frames := CallerFrames.peers
  effect := by
    intro fs t s j f nextT nextS stateT stateS policy before found next effect
    obtain ⟨frames, keeps⟩ := frame_peer_effect before.peers policy found next effect
    obtain ⟨a, b, atT, atS, atCaller⟩ := before.caller
    have lookup := keeps.1 0 (Nat.zero_ne_add_one j)
    have after : phase (a, stateT) (b, stateS) := by
      cases effect with
      | idle => exact atCaller
      | @store v w p member values =>
        obtain ⟨_, _, _, _, _, pt, ps⟩ := before.peers.atPeer found
        exact caller.overwrite atCaller (before.sites found member)
          (runtime_policy (policy.permit found member)) (pt p member) (ps p member) values
    exact ⟨⟨frames, ⟨a, b, lookup.1.trans atT, lookup.2.trans atS, after⟩, before.sites⟩, keeps⟩
  append := by
    intro fs t s j parent child pt ps ct cs before split parentPair childPair
    exact ⟨frames_append (m := m) before.peers split parentPair childPair,
      caller_at_append before.caller,
      fun {_ _ p} found member =>
        split_sites (admit := admit) (fun {_ _} old {_} inside => before.sites old inside) split found member⟩

theorem caller_at_view {phase : Slot → Slot → Prop} (site : Option Site) (plans : Plans) (t s : Pool) :
    Caller.At phase (viewFor site plans t) (viewFor site plans s) ↔ Caller.At phase t s := by
  have main (p : Pool) : (viewFor site plans p).threads[0]? = p.threads[0]? := by
    rw [viewFor, Family.mask_visible _ rfl]
    cases site with
    | none => rfl
    | some loop => exact List.getElem?_set_ne (Nat.succ_ne_zero loop.peer)
  simp only [Caller.At, main, viewFor_state]

private theorem view_other {t t' : Pool} (site : Option Site) (plans : Plans)
    (length : t'.threads.length = t.threads.length) (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]?)
    {i : Nat} (apart : i ≠ 0) :
    (viewFor site plans t').threads[i]? = (viewFor site plans t).threads[i]? := by
  rw [viewFor, viewFor, Family.mask_lookup, Family.mask_lookup]
  congr 1
  cases site with
  | none => exact other i apart
  | some loop =>
    change (t'.threads.set (loop.peer + 1) _)[i]? = (t.threads.set (loop.peer + 1) _)[i]?
    by_cases selected : i = loop.peer + 1
    · subst i
      by_cases bound : loop.peer + 1 < t.threads.length
      · rw [List.getElem?_set_self bound, List.getElem?_set_self (length.symm ▸ bound)]
      · have outside := Nat.le_of_not_gt bound
        have current : t'.threads.length ≤ loop.peer + 1 := length.symm ▸ outside
        rw [List.getElem?_eq_none (by simpa using current), List.getElem?_eq_none (by simpa using outside)]
    · rw [List.getElem?_set_ne (Ne.symm selected), List.getElem?_set_ne (Ne.symm selected), other i apart]

private theorem caller_frames_after {m : Model} {site : Option Site} {phase : Slot → Slot → Prop}
    {admit : Sparse.Place → Prop} {fs : List Footprint} {plans : Plans} {t s t' s' : Pool}
    (before : CallerFrames (runtime m site) phase admit fs (viewFor site plans t) (viewFor site plans s))
    (atCaller : Caller.At phase t' s')
    (lenT : t'.threads.length = t.threads.length) (lenS : s'.threads.length = s.threads.length)
    (other : ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?)
    (keeps : ∀ {j : Nat} {fp : Footprint}, fs[j]? = some fp → ∀ {p : Sparse.Place}, p ∈ fp →
      Keeps p t.state t'.state ∧ Keeps p s.state s'.state) :
    CallerFrames (runtime m site) phase admit fs (viewFor site plans t') (viewFor site plans s') := by
  refine ⟨?_, (caller_at_view site plans t' s').mpr atCaller, before.sites⟩
  constructor
  · rw [viewFor_length, lenT, ← viewFor_length site plans t]
    exact before.peers.targetLength
  · rw [viewFor_length, lenS, ← viewFor_length site plans s]
    exact before.peers.sourceLength
  · intro j footprint found
    obtain ⟨x, y, peerT, peerS, related, pt, ps⟩ := before.peers.atPeer found
    have sameT := view_other site plans lenT (fun i neq => (other i neq).1) (Nat.succ_ne_zero j)
    have sameS := view_other site plans lenS (fun i neq => (other i neq).2) (Nat.succ_ne_zero j)
    exact ⟨x, y, sameT.trans peerT, sameS.trans peerS, related,
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit
        (by rw [viewFor_state, viewFor_state]; exact (keeps found member).1) (pt p member),
      fun p member => PhaseScheduler.Peer.Reciprocal.preserve_permit
        (by rw [viewFor_state, viewFor_state]; exact (keeps found member).2) (ps p member)⟩

theorem caller_step_other {program : OpenCall.Program} {t t' : Pool}
    (edge : Step program t 0 [] t') :
    t'.threads.length = t.threads.length ∧ ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? := by
  cases empty_step_iff.mp edge
  exact ⟨List.length_set, fun _ apart => List.getElem?_set_ne apart.symm⟩

theorem caller_run_other {program : OpenCall.Program} {s s' : Pool} {n : Nat}
    (run : Finite.Steps program s (List.replicate n 0) s')
    (length : s'.threads.length = s.threads.length) (i : Nat) (apart : i ≠ 0) :
    s'.threads[i]? = s.threads[i]? := by
  by_cases old : i < s.threads.length
  · exact Fair.steps_other run old (fun member => apart (List.eq_of_mem_replicate member))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem caller_operations {m : Model} {site : Option Site} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : Caller (runtime m site) phase admit)
    (tables : site.elim True (fun loop => Tables (installed m loop) loop)) :
    OperationsFor m site (CallerFrames (runtime m site) phase admit) where
  transport := caller_frame_transport caller
  loopTables := tables
  callerProgress := by
    intro fs plans t s e framed safe found
    exact caller.progress ((caller_at_view site plans t s).mp framed.caller) safe found
  callerStep := by
    intro fs plans t s t' spawned policy before cycle safe actual
    obtain ⟨rfl, n, s', run, atCaller, lenS, rank, frame⟩ :=
      caller.step ((caller_at_view site plans t s).mp before.caller) safe actual
    obtain ⟨lenT, otherT⟩ := caller_step_other actual
    have other (i : Nat) (apart : i ≠ 0) :
        t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
      ⟨otherT i apart, caller_run_other run lenS i apart⟩
    have keeps {j : Nat} {footprint : Footprint} (found : fs[j]? = some footprint)
        {p : Sparse.Place} (member : p ∈ footprint) : Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
      obtain ⟨_, _, _, _, _, pt, ps⟩ := before.peers.atPeer found
      have targetPermit : StablePermit p t.state := by simpa only [viewFor_state] using pt p member
      have sourcePermit : StablePermit p s.state := by simpa only [viewFor_state] using ps p member
      exact frame p (before.sites found member) (runtime_policy (policy.permit found member)) targetPermit sourcePermit
    have next : LoopCycle site t' s' := by
      cases site with
      | none => trivial
      | some loop =>
        obtain ⟨keepT, keepS⟩ := other (loop.peer + 1) (Nat.succ_ne_zero _)
        change Cycling loop _ _
        rw [keepT, keepS]
        exact cycle
    exact ⟨rfl, lenT, n, s', run, caller_frames_after before atCaller lenT lenS other keeps, next, rank, keeps⟩
  returned := by
    intro fs t s i v framed found
    cases i with
    | zero => exact caller.returned framed.caller found
    | succ j =>
      have bound := (List.getElem?_eq_some_iff.mp found).1
      rw [framed.peers.targetLength] at bound
      obtain ⟨fp, atPeer⟩ : ∃ fp, fs[j]? = some fp :=
        ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨_, _, atT, atS, peer, _, _⟩ := framed.peers.atPeer atPeer
      cases Option.some.inj (atT.symm.trans found)
      obtain ⟨rfl, rfl⟩ := (finite_machine (m := runtime m site)).returned peer
      exact ⟨_, atS, rfl, rfl, fun impossible => (Nat.succ_ne_zero j impossible).elim⟩

theorem assemble_initial {m : Model} {site : Option Site} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (peers : InitialPeersFor m.scalarRel site fs plans t s) (caller : Caller.At phase t s) (sites : AdmittedSites admit fs)
    (bytes : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      PublicAt m.scalarRel t.state.heap s.state.heap p.location) :
    RelatedFor m (CallerFrames (runtime m site) phase admit) site fs plans t s := by
  refine ⟨peers.length, ⟨peers.frames, (caller_at_view site plans t s).mpr caller, sites⟩,
    peers.loopPlace, peers.loopOrdinary, peers.loop, ?_⟩
  intro j plan found
  have pending := peers.atPending found
  exact ⟨pending, fun p member => bytes pending.footprint member⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
