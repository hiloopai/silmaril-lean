module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork (Split splitFootprints)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site Cycling Tables)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (cycle_at cycle_progress cycle_step)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal (preserve_permit)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite (empty_of_ready)

theorem overwrite_frame {m : Model} {fp : Footprint} {t s : Sparse.State}
    {loc : Location} {v w : Sparse.Scalar} (values : m.scalarRel v w)
    (frame : Frame m fp t s) :
    Frame m fp (overwrite t loc v) (overwrite s loc w) := by
  refine ⟨fun p member => overwrite_permit (frame.target p member) loc v,
    fun p member => overwrite_permit (frame.source p member) loc w, ?_⟩
  intro p member
  by_cases same : p.location = loc
  · intro a atT
    have eq : v = a := by simpa [overwrite, same] using atT
    exact ⟨w, by simp [overwrite, same], eq ▸ values⟩
  · simpa only [PublicAt, overwrite, Sparse.State.heap, same, ite_false] using frame.publicByte p member

theorem frame_of_keeps {m : Model} {fp : Footprint} {t s t' s' : Sparse.State}
    (frame : Frame m fp t s) (keeps : ∀ p ∈ fp, Keeps p t t' ∧ Keeps p s s') :
    Frame m fp t' s' := by
  refine ⟨fun p member => preserve_permit (keeps p member).1 (frame.target p member),
    fun p member => preserve_permit (keeps p member).2 (frame.source p member), ?_⟩
  intro p member
  obtain ⟨tByte, sByte⟩ := keeps p member
  simpa only [PublicAt, tByte.heap, sByte.heap] using frame.publicByte p member

theorem frame_effect {m : Model} {write fp : Footprint} {t s t' s' : Sparse.State}
    (frame : Frame m fp t s) (effect : PeerEffect m.scalarRel write t s t' s') :
    Frame m fp t' s' := by
  cases effect with
  | idle => exact frame
  | store _ values => exact overwrite_frame values frame

theorem split_policy {m : Model} {loops : Layout} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    (policy : Footprints m loops fs) (split : Split fs j parent child) :
    Footprints m loops (splitFootprints fs j parent child) := by
  refine ⟨Fork.split_policy policy.ordinary split, policy.separate, ?_, policy.disjoint⟩
  intro i loop k fp loopAt fpAt place ordinary member ordinaryMember
  exact Fork.split_sites (admit := fun q => place.location.1 ≠ q.location.1)
    (fun {_ _} found {_} inside => policy.apart loopAt found member inside) split fpAt ordinaryMember

theorem slots_birth {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' s' : Pool} {j : Nat} {plan : Spin.Tree.Plan} {parent child : Footprint}
    {ct cs : Source.Expr}
    (before : Slots m loops fs plans t s) (atPlan : plans[j]? = some (some plan))
    (matched : Fork.Matched m.sourceProgram (j + 1) ct cs t s t' s') :
    Slots m loops (splitFootprints fs j parent child) (Spin.Tree.consume plans j plan) t' s' := by
  constructor
  intro k loop found
  obtain ⟨footprint, noPlan, cycle, frame⟩ := before.atSlot found
  have apart : k ≠ j := by
    rintro rfl
    rw [atPlan] at noPlan
    cases noPlan
  obtain ⟨e, _, lookup, _, _⟩ := cycle_at cycle
  obtain ⟨keepT, keepS⟩ := matched.oldLookups (k + 1) (List.getElem?_eq_some_iff.mp lookup).1
    (fun eq => apart (Nat.succ.inj eq))
  have bound := (List.getElem?_eq_some_iff.mp footprint).1
  have nextFootprint : (splitFootprints fs j parent child)[k]? = some [] := by
    rw [splitFootprints, List.getElem?_append_left (by simpa using bound), List.getElem?_set_ne apart.symm]
    exact footprint
  have nextPlan : (Spin.Tree.consume plans j plan)[k]? = some none := by
    have old := (List.getElem?_eq_some_iff.mp noPlan).1
    rw [Spin.Tree.consume, List.getElem?_append_left (by simpa using old), List.getElem?_set_ne apart.symm]
    exact noPlan
  exact ⟨nextFootprint, nextPlan,
    by simpa only [keepT, keepS] using cycle, by simpa only [matched.states.1, matched.states.2] using frame⟩

theorem cyclic_progress {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {j : Nat} {loop : Site}
    (tables : Tables m loops) (found : loops.at j = some loop) (slots : Slots m loops fs plans t s) :
    Fork.activeAt t (j + 1) ∧ Fork.activeAt s (j + 1) ∧ ∃ next, Fork.Step m.targetProgram t (j + 1) [] next := by
  obtain ⟨_, _, cycle, frame⟩ := slots.atSlot found
  obtain ⟨e, f, atT, atS, paired⟩ := cycle_at cycle
  obtain ⟨_, _, edge⟩ := cycle_progress tables found frame.target paired
  exact ⟨⟨e, atT⟩, ⟨f, atS⟩, _, Fork.empty_step_iff.mpr (.run atT edge)⟩

theorem match_selected {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (policy : Footprints m loops fs) (before : Slots m loops fs plans t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
        Slots m loops fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' ∧
        PeerEffect m.scalarRel loop.footprint t.state s.state t'.state s'.state := by
  obtain ⟨_, _, cycle, frame⟩ := before.atSlot found
  obtain ⟨e, f, atT, atS, paired⟩ := cycle_at cycle
  have empty := empty_of_ready atT (cycle_progress tables found frame.target paired) actual
  subst spawned
  cases Fork.empty_step_iff.mp actual with
  | @run expr next state lookup edge =>
    cases Option.some.inj (atT.symm.trans lookup)
    obtain ⟨_, nextS, stateS, sourceEq, edgeS, after, effect⟩ :=
      cycle_step tables found frame.target frame.source paired edge
    cases Sum.inl.inj sourceEq
    have boundT := (List.getElem?_eq_some_iff.mp atT).1
    have boundS := (List.getElem?_eq_some_iff.mp atS).1
    refine ⟨rfl, List.length_set, s.replace (j + 1) nextS stateS, Fork.empty_step_iff.mpr (.run atS edgeS),
      ⟨?_⟩, ⟨fun _ ne => ⟨replace_other ne, replace_other ne⟩, ?_⟩, effect⟩
    · intro k other atLoop
      obtain ⟨fp, noPlan, old, oldFrame⟩ := before.atSlot atLoop
      refine ⟨fp, noPlan, ?_, frame_effect oldFrame effect⟩
      by_cases same : k = j
      · subst k
        cases Option.some.inj (found.symm.trans atLoop)
        simpa only [Concurrent.Pool.replace, List.getElem?_set_self boundT, List.getElem?_set_self boundS] using after
      · have apart : k + 1 ≠ j + 1 := fun eq => same (Nat.succ.inj eq)
        simpa only [replace_other apart] using old
    · intro k fp fpAt _ q member
      exact effect_other effect (fun place inside => (policy.apart found fpAt inside member).symm)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
