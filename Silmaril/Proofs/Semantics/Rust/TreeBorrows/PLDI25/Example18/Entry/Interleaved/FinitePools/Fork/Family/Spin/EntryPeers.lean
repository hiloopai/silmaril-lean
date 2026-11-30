module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryReplay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryMain
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryTables

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans pendingAt mask)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park Cycling Tables)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
open Concurrent (Reducible)
open PhaseScheduler (Model)

theorem alias_transport {m : Model} {site : Site} (programs : Programs m site) :
    FrameTransport m (Aliases.Related m) where
  frames := fun ⟨_, _, _, _, frames, _⟩ => frames
  effect := Aliases.frame_effect programs.caller
  append := frame_append

private theorem get_footprint {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {e : Source.Expr}
    (frames : Frames m.scalarRel fs (mask plans (park site t)) (mask plans (park site s)))
    (found : t.threads[j + 1]? = some (.inl e)) :
    ∃ f, fs[j]? = some f := by
  have bound := (List.getElem?_eq_some_iff.mp found).1
  have len : t.threads.length = fs.length + 1 := by
    simpa only [Family.mask_length, park, Concurrent.Pool.replace, List.length_set] using frames.targetLength
  rw [len] at bound
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩

theorem peer_ready_for {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {e : Source.Expr} (tables : Tables (installed m site) site) (frames : Frames m.scalarRel fs (mask plans (park site t)) (mask plans (park site s)))
    (loopPlace : fs[site.peer]? = some [site.place])
    (cycling : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?)
    (visible : pendingAt plans (j + 1) = none) (found : t.threads[j + 1]? = some (.inl e)) :
    Reducible (Scheduled.Step (installed m site).targetProgram) t.state e := by
  obtain ⟨_, atPlace⟩ := get_footprint (m := m) frames found
  obtain ⟨_, _, target, _, script, pt, _⟩ := frames.atPeer atPlace
  by_cases loop : j = site.peer
  · subst j
    cases Option.some.inj (atPlace.symm.trans loopPlace)
    obtain ⟨_, _, loopT, _, cycle⟩ := cycle_at cycling
    cases Option.some.inj (found.symm.trans loopT)
    exact cycle_progress tables (pt _ (by simp)) cycle
  · have apart : j + 1 ≠ site.peer + 1 := fun eq => loop (Nat.succ.inj eq)
    have actual := (ordinary_lookup (site := site) visible apart).trans found
    cases Option.some.inj (target.symm.trans actual)
    exact finite_machine.progress (m := installed m site) pt script

theorem peer_ready_framed {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {e : Source.Expr} (programs : Programs m site) (framed : Aliases.Related m fs (mask plans (park site t)) (mask plans (park site s)))
    (loopPlace : fs[site.peer]? = some [site.place])
    (cycling : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?)
    (visible : pendingAt plans (j + 1) = none) (found : t.threads[j + 1]? = some (.inl e)) :
    Reducible (Scheduled.Step (installed m site).targetProgram) t.state e :=
  peer_ready_for (loop_tables programs) ((alias_transport programs).frames framed) loopPlace cycling visible found

theorem peer_ready {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {e : Source.Expr} (programs : Programs m site) (rel : Related m site fs plans t s)
    (visible : pendingAt plans (j + 1) = none) (found : t.threads[j + 1]? = some (.inl e)) :
    Reducible (Scheduled.Step (installed m site).targetProgram) t.state e :=
  peer_ready_framed programs rel.family.framed rel.loopPlace rel.loop visible found

private theorem frame_selection {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {f : Footprint} {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (transport : FrameTransport m framedRel) (policy : Policy m fs) (before : framedRel fs (mask plans (park site t)) (mask plans (park site s)))
    (atPlace : fs[j]? = some f) (visible : pendingAt plans (j + 1) = none)
    (next : PeerRelated m.scalarRel f
      (if j + 1 = site.peer + 1 then .inr (.val []) else nextT)
      (if j + 1 = site.peer + 1 then .inr (.val []) else nextS))
    (effect : PeerEffect m.scalarRel f t.state s.state stateT stateS)
    :
    framedRel fs (mask plans (park site (t.replace (j + 1) nextT stateT)))
      (mask plans (park site (s.replace (j + 1) nextS stateS))) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) := by
  obtain ⟨framed, kept⟩ := transport.effect policy before atPlace next effect
  rw [← shadow_replace _ _ visible, ← shadow_replace _ _ visible] at framed
  exact ⟨framed, ⟨fun _ ne => ⟨List.getElem?_set_ne ne.symm, List.getElem?_set_ne ne.symm⟩, kept.2⟩⟩

theorem match_peer_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (transport : FrameTransport m framedRel) (tables : Tables (installed m site) site) (policy : Policy m fs) (before : framedRel fs (mask plans (park site t)) (mask plans (park site s)))
    (loopPlace : fs[site.peer]? = some [site.place])
    (cycling : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?)
    (visible : pendingAt plans (j + 1) = none)
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧
        framedRel fs (mask plans (park site t')) (mask plans (park site s')) ∧
        Cycling site t'.threads[site.peer + 1]? s'.threads[site.peer + 1]? ∧ KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨e, found⟩ := Finite.selected_lookup actual
  have empty := Finite.empty_of_ready found (peer_ready_for tables (transport.frames before) loopPlace cycling visible found) actual
  subst spawned
  have frames := transport.frames before
  obtain ⟨f, atPlace⟩ := get_footprint (m := m) frames found
  obtain ⟨_, _, atT, atS, paired, pt, ps⟩ := frames.atPeer atPlace
  cases empty_step_iff.mp actual with
  | @run expr next state atActual edge =>
    cases Option.some.inj (found.symm.trans atActual)
    refine ⟨rfl, List.length_set, ?_⟩
    by_cases loop : j = site.peer
    · subst j
      cases Option.some.inj (atPlace.symm.trans loopPlace)
      obtain ⟨_, _, loopT, loopS, cycle⟩ := cycle_at cycling
      cases Option.some.inj (found.symm.trans loopT)
      obtain ⟨_, nextS, _, sourceEq, step, nextCycle, effect⟩ :=
        cycle_step tables (pt _ (by simp)) (ps _ (by simp)) cycle edge
      cases Sum.inl.inj sourceEq
      have source := empty_step_iff.mpr (.run loopS step)
      obtain ⟨framed, keeps⟩ := frame_selection (t := t) (s := s) (site := site) (nextT := next) (nextS := nextS) transport policy before atPlace
        visible (by simp; exact .done) effect
      refine ⟨_, source, framed, ?_, keeps⟩
      simpa only [Concurrent.Pool.replace, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp loopS).1] using nextCycle
    · have apart : j + 1 ≠ site.peer + 1 := fun eq => loop (Nat.succ.inj eq)
      have same := (ordinary_lookup (site := site) visible apart).trans found
      cases Option.some.inj (atT.symm.trans same)
      obtain ⟨nextS, _, run, nextPair, effect⟩ := finite_machine.step (m := installed m site) paired pt ps edge
      cases run with
      | cons step tail =>
        cases tail
        have liveS := (ordinary_lookup (site := site) visible apart).symm.trans atS
        have source := empty_step_iff.mpr (.run liveS step)
        obtain ⟨framed, keeps⟩ := frame_selection (t := t) (s := s) (site := site) (nextT := next) (nextS := nextS) transport policy before atPlace
          visible (by simpa [loop, installed] using nextPair) effect
        refine ⟨_, source, framed, ?_, keeps⟩
        simpa only [Concurrent.Pool.replace, List.getElem?_set_ne apart] using cycling

theorem match_peer_framed {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (before : Aliases.Related m fs (mask plans (park site t)) (mask plans (park site s)))
    (loopPlace : fs[site.peer]? = some [site.place])
    (cycling : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?)
    (visible : pendingAt plans (j + 1) = none)
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧
        Aliases.Related m fs (mask plans (park site t')) (mask plans (park site s')) ∧
        Cycling site t'.threads[site.peer + 1]? s'.threads[site.peer + 1]? ∧ KeepsOthers fs (j + 1) t s t' s' :=
  match_peer_for (alias_transport programs) (loop_tables programs) policy before loopPlace cycling visible actual

theorem match_peer {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (visible : pendingAt plans (j + 1) = none)
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧
        Related m site fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨empty, length, s', source, framed, cycle, keeps⟩ :=
    match_peer_framed programs policy rel.family.framed rel.loopPlace rel.loop visible actual
  subst spawned
  exact ⟨rfl, length, s', source, after_ordinary (n := 1) rel visible framed cycle actual (.cons source .refl), keeps⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
