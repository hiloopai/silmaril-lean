module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Simulation
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site Tables view park)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps Separate StablePermit)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite PhaseUsing Away)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (hidden_step Visible step_project bound_step park_lookup park_length visible_at)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (caller_step_other caller_run_other caller_frames_after after_ordinary_for)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (overwrite_separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal (preserve_permit)

theorem entry_overwrite {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : CallerOverwrite m phase admit) : CallerOverwrite m (Spin.Tree.EntryPosition m phase) admit := by
  intro t s p v w oldT oldS position allowed separate values atT atS
  cases position with
  | phase phase => exact .phase (caller phase allowed separate values atT atS)
  | entry pre =>
    cases pre with
    | pair preT preS phase =>
      obtain ⟨target, keepT⟩ := Interleaved.transport (v := v) separate.protectedBlock separate.pointerBlock atT preT
      obtain ⟨source, keepS⟩ := Interleaved.transport (v := w) separate.protectedBlock separate.pointerBlock atS preS
      exact .entry (.pair target source (caller phase allowed separate values (keepT.heap.trans atT) (keepS.heap.trans atS)))

theorem cps_overwrite {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {pending : Source.Expr → Source.Expr → Prop} :
    CallerOverwrite m (Spin.Tree.EntryPosition m (PhaseUsing m plan reads pending)) (Away plan) :=
  entry_overwrite (fun phase allowed separate values atT atS => overwrite_separate allowed separate values atT atS phase)

private theorem overwrite_from_effect {m : Model} {fp : Footprint} {t s t' s' : Sparse.State}
    {a b : Thread} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (old : phase (a, t) (b, s)) (frame : Frame m fp t s) (caller : CallerOverwrite m phase admit)
    (publicSites : ∀ p ∈ fp, Separate m p) (admitted : ∀ p ∈ fp, admit p)
    (effect : PeerEffect m.scalarRel fp t s t' s') : phase (a, t') (b, s') := by
  cases effect with
  | idle => exact old
  | @store _ _ p member values =>
    obtain ⟨_, atT⟩ := (frame.target p member).allocated
    obtain ⟨_, atS⟩ := (frame.source p member).allocated
    exact caller old (admitted p member) (publicSites p member) values atT atS

theorem match_cyclic {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (policy : Footprints m loops fs) (caller : CallerOverwrite m phase admit)
    (admitted : ∀ p ∈ loop.footprint, admit p)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
        Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨rfl, lenT, s', edge, cycles, keeps, effect⟩ := match_selected tables found policy before.cycles actual
  have lenS : s'.threads.length = s.threads.length := by
    cases Fork.empty_step_iff.mp edge
    exact List.length_set
  have parkT := hidden_step found actual
  have parkS := hidden_step found edge
  have viewT : (view loops plans t').threads = (view loops plans t).threads := by
    simp only [view, Fork.Family.mask, parkT]
  have viewS : (view loops plans s').threads = (view loops plans s).threads := by
    simp only [view, Fork.Family.mask, parkS]
  have old : Spin.Tree.CallerFrames m phase admit fs (view loops plans t) (view loops plans s) :=
    before.tree.framed
  obtain ⟨slotT, slotS, atT, atS, position⟩ := old.caller
  have related := overwrite_from_effect position (before.cycles.atSlot found).2.2.2 caller
    (policy.separate found) admitted effect
  refine ⟨rfl, lenT, s', edge, ⟨lenT.symm ▸ before.targetBound, lenS.symm ▸ before.sourceBound,
    ⟨before.tree.length, ⟨?_, ⟨slotT, slotS, viewT.symm ▸ atT, viewS.symm ▸ atS, related⟩, old.sites⟩,
      True.intro, True.intro, True.intro, ?_⟩, cycles⟩, keeps⟩
  · refine ⟨viewT.symm ▸ old.peers.targetLength, viewS.symm ▸ old.peers.sourceLength, ?_⟩
    intro k fp atFP
    obtain ⟨a, b, peerT, peerS, pair, pt, ps⟩ := old.peers.atPeer atFP
    have preserves (q : Sparse.Place) (member : q ∈ fp) :
        Keeps q t.state t'.state ∧ Keeps q s.state s'.state := by
      by_cases same : k = j
      · subst k
        cases Option.some.inj (atFP.symm.trans (before.cycles.atSlot found).1)
        exact (List.not_mem_nil member).elim
      · exact keeps.2 atFP (fun eq => same (Nat.succ.inj eq)) member
    exact ⟨a, b, viewT.symm ▸ peerT, viewS.symm ▸ peerS, pair,
      fun q member => preserve_permit (preserves q member).1 (pt q member),
      fun q member => preserve_permit (preserves q member).2 (ps q member)⟩
  · intro k plan pending
    have old := before.tree.atPending pending
    have apart : k + 1 ≠ j + 1 := by
      intro eq
      have same := Nat.succ.inj eq
      subst k
      rw [(before.cycles.atSlot found).2.1] at pending
      cases pending
    refine ⟨⟨old.certified, old.footprint, ?_⟩, ?_⟩
    · simpa only [parkT, parkS] using old.code
    · intro q member
      obtain ⟨keepT, keepS⟩ := keeps.2 old.footprint apart member
      simpa only [PublicAt, park, keepT.heap, keepS.heap] using old.publicByte q member

private theorem exact_frame {m : Model} {admit : Sparse.Place → Prop} {t s t' s' : Sparse.State}
    {p : Sparse.Place} (effect : CallerEffect m admit t s t' s') (site : admit p)
    (policy : PhaseScheduler.Peer.Policy m p) (pt : StablePermit p t) (ps : StablePermit p s) :
    Keeps p t t' ∧ Keeps p s s' := by
  rcases effect with keep | effect
  · exact keep p site policy.toSeparate pt ps
  · cases effect with
    | pure => exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    | @store q v w allowed values =>
      have apart : p.location ≠ q.location := fun eq => policy.callees q allowed (congrArg Prod.fst eq)
      exact ⟨⟨by simp [OpenCall.overwrite, apart], rfl⟩, ⟨by simp [OpenCall.overwrite, apart], rfl⟩⟩

private theorem cyclic_frame {m : Model} {admit : Sparse.Place → Prop} {t s t' s' : Sparse.State}
    {fp : Footprint} (effect : CallerEffect m admit t s t' s') (frame : Frame m fp t s)
    (admitted : ∀ p ∈ fp, admit p) (separate : ∀ p ∈ fp, Separate m p) :
    Frame m fp t' s' := by
  rcases effect with keep | effect
  · exact frame_of_keeps frame (fun p member =>
      keep p (admitted p member) (separate p member) (frame.target p member) (frame.source p member))
  · cases effect with
    | pure => exact frame
    | store _ values => exact overwrite_frame values frame

private theorem project_trace {loops : Layout} {program : OpenCall.Program} {p q : Pool} {is : List Nat}
    (bound : loops.length + 1 ≤ p.threads.length) (visible : ∀ i ∈ is, Visible loops i)
    (trace : Fork.Finite.Steps program p is q) : Fork.Finite.Steps program (park loops p) is (park loops q) := by
  induction trace with
  | refl => exact .refl
  | cons first _ ih =>
    exact .cons (step_project bound (visible _ (by simp)) first)
      (ih (bound_step bound first) (fun i member => visible i (by simp [member])))

theorem after_caller {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s t' s' : Pool} {n : Nat}
    (policy : Footprints m loops fs)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (actual : Fork.Step m.targetProgram t 0 [] t')
    (source : Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s')
    (length : s'.threads.length = s.threads.length)
    (position : Spin.Tree.Caller.At phase t' s')
    (effect : CallerEffect m admit t.state s.state t'.state s'.state) :
    Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t' s' ∧
      t'.threads.length = t.threads.length := by
  obtain ⟨lenT, otherT⟩ := caller_step_other actual
  have other (i : Nat) (apart : i ≠ 0) :
      t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? :=
    ⟨otherT i apart, caller_run_other source length i apart⟩
  have exactKeeps {j : Nat} {fp : Footprint} {p : Sparse.Place} (found : fs[j]? = some fp) (member : p ∈ fp) :
      Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
    obtain ⟨_, _, _, _, _, pt, ps⟩ := before.tree.framed.peers.atPeer found
    exact exact_frame effect (before.tree.framed.sites found member)
      (policy.ordinary.permit found member) (pt p member) (ps p member)
  have parkOther (i : Nat) (apart : i ≠ 0) :
      (park loops t').threads[i]? = (park loops t).threads[i]? ∧
        (park loops s').threads[i]? = (park loops s).threads[i]? := by
    simp only [park_lookup, (other i apart).1, (other i apart).2, and_self]
  have atPark : Spin.Tree.Caller.At phase (park loops t') (park loops s') := by
    obtain ⟨a, b, atT, atS, linked⟩ := position
    exact ⟨a, b, (visible_at (loops := loops) (i := 0) True.intro).trans atT,
      (visible_at (loops := loops) (i := 0) True.intro).trans atS, linked⟩
  have frames := caller_frames_after (site := none) before.tree.framed atPark
    (by simpa only [park_length] using lenT) (by simpa only [park_length] using length) parkOther
    (fun {_ _} found {_} member => exactKeeps found member)
  have matched := project_trace before.sourceBound (fun i member => by
    have same : i = 0 := List.eq_of_mem_replicate member
    subst i
    exact True.intro) source
  have tree := after_ordinary_for before.tree rfl frames True.intro
    (step_project before.targetBound (show Visible loops 0 from True.intro) actual) matched
    (fun {_ _} found _ {_} member => exactKeeps found member)
  refine ⟨⟨lenT.symm ▸ before.targetBound, length.symm ▸ before.sourceBound, tree, ⟨?_⟩⟩, lenT⟩
  intro j loop found
  obtain ⟨fp, plan, code, frame⟩ := before.cycles.atSlot found
  obtain ⟨keepT, keepS⟩ := other (j + 1) (Nat.succ_ne_zero j)
  exact ⟨fp, plan, by simpa only [keepT, keepS] using code, cyclic_frame effect frame (admitted found) (policy.separate found)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
