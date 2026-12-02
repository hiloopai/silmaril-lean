module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Simulation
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
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite PhaseUsing Away)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (hidden_step)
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

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
