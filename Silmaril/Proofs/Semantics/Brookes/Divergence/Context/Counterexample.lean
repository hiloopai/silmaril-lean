module

public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Context

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

private def needsReset : Machine Bool (Option Bool) Unit where
  inspect
    | none => .inr ⟨fun label next => label = .visible (false, true) ∧ next = some false⟩
    | some false => .inr ⟨fun label next => label = .visible (false, false) ∧ next = some true⟩
    | some true => .inr ⟨fun label next => label = .silent ∧ next = some true⟩

private def stuck : Machine Bool Unit Unit := ⟨fun _ => .inr ⟨fun _ _ => False⟩⟩

private def reset : Machine Bool (Option Unit) Unit :=
  Machine.once (Round.atomic fun s t _ => s = true ∧ t = false)

private theorem completed_eq_bot {X : Type} (m : Machine Bool X Unit)
    (active : ∀ x, ∃ round, m.inspect x = .inr round) (x : X) : m.completed x = ⊥ := by
  have noFinish {x word a} (path : m.Finishes x word a) : False := by
    induction path with
    | @done x _ hd _ =>
      obtain ⟨_, ha⟩ := active x
      rw [ha] at hd
      cases hd
    | step _ _ _ ih => exact ih
  apply Behavior.ext
  intro word a
  constructor
  · rintro ⟨_, ⟨_, path⟩, _⟩
    exact noFinish path
  · exact False.elim

private theorem needsReset_completed : needsReset.completed none = ⊥ := by
  apply completed_eq_bot
  intro x
  cases x with
  | none => exact ⟨_, rfl⟩
  | some b => cases b <;> exact ⟨_, rfl⟩

private theorem stuck_completed : stuck.completed () = ⊥ :=
  completed_eq_bot stuck (fun _ => ⟨_, rfl⟩) ()

private theorem needsReset_no_run (s : Bool) : ¬Nonempty (needsReset.InfiniteRun none s) := by
  rintro ⟨run⟩
  have first := run.steps 0
  rw [run.starts] at first
  change run.label 0 = .visible (false, true) ∧ run.control 1 = some false at first
  have second := run.steps 1
  rw [first.2] at second
  change run.label 1 = .visible (false, false) ∧ run.control 2 = some true at second
  have firstStore := run.realizes 0
  have secondStore := run.realizes 1
  rw [first.1] at firstStore
  rw [second.1] at secondStore
  have incompatible : true = false :=
    (congrArg Prod.snd firstStore).trans (congrArg Prod.fst secondStore).symm
  exact Bool.noConfusion incompatible

private theorem stuck_no_run (s : Bool) : ¬Nonempty (stuck.InfiniteRun () s) :=
  fun ⟨run⟩ => run.steps 0

private theorem no_behavior_of {X : Type} {m : Machine Bool X Unit} {x : X} {s : Bool}
    (finite : m.completed x = ⊥) (infinite : ¬Nonempty (m.InfiniteRun x s)) :
    m.NoBehavior x s := by
  refine ⟨?_, infinite⟩
  rw [finite]
  rintro ⟨_, _, h⟩
  exact h

private theorem isolated_refines {X Y : Type} {p : Machine Bool X Unit} {q : Machine Bool Y Unit}
    {x : X} {y : Y} (finite : p.completed x = q.completed y)
    (noRun : ∀ s, ¬Nonempty (p.InfiniteRun x s)) : p.ObservationsLE x q y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finite]
    exact fun {_ _} h => h
  · rintro s _ ⟨run, _, _⟩
    exact (noRun s ⟨run⟩).elim
  · rintro s _ ⟨run, _, _, _⟩
    exact (noRun s ⟨run⟩).elim

private def assistedRun : (needsReset.parallel reset).InfiniteRun (none, none) false where
  control
    | 0 => (none, none)
    | 1 => (some false, none)
    | 2 => (some false, some ())
    | _ + 3 => (some true, some ())
  store
    | 1 => true
    | _ => false
  label
    | 0 => .visible (false, true)
    | 1 => .visible (true, false)
    | 2 => .visible (false, false)
    | _ + 3 => .silent
  starts := rfl
  initialStore := rfl
  steps
    | 0 => Machine.parallel_steps_iff.mpr (.inl ⟨⟨rfl, rfl⟩, rfl⟩)
    | 1 => Machine.parallel_steps_iff.mpr (.inr ⟨⟨(), ⟨rfl, rfl⟩, rfl⟩, rfl⟩)
    | 2 => Machine.parallel_steps_iff.mpr (.inl ⟨⟨rfl, rfl⟩, rfl⟩)
    | _ + 3 => Machine.parallel_steps_iff.mpr (.inl ⟨⟨rfl, rfl⟩, rfl⟩)
  realizes
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl

private theorem assisted_diverges : (needsReset.parallel reset).SilentDivergence (none, none) false
    [(false, true), (true, false), (false, false)] := by
  refine ⟨assistedRun, 3, rfl, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem assisted_diverges_iff (initial : Bool) :
    (needsReset.parallel reset).SilentDivergence (none, none) initial
      [(false, true), (true, false), (false, false)] ↔ initial = false := by
  constructor
  · rintro ⟨run, n, observed, _⟩
    have realized := run.prefix_runs n
    rw [observed] at realized
    cases realized
    rfl
  · rintro rfl
    exact assisted_diverges

private theorem stuck_with_peer_no_run (s : Bool) :
    ¬Nonempty ((stuck.parallel reset).InfiniteRun ((), none) s) := by
  rintro ⟨run⟩
  have first := run.steps 0
  rw [run.starts] at first
  rcases Machine.parallel_steps_iff.mp first with ⟨bad, _⟩ | ⟨peerStep, _⟩
  · exact bad
  · obtain ⟨_, _, returned⟩ := peerStep
    rcases Machine.parallel_steps_iff.mp (run.steps 1) with ⟨bad, _⟩ | ⟨peerStep, _⟩
    · exact bad
    · rw [← returned] at peerStep
      exact peerStep

theorem isolated_observations_counterexample :
    let peer : Machine Bool (Option Unit) Unit :=
      Machine.once (Round.atomic fun s t _ => s = true ∧ t = false)
    ∃ (p : Machine Bool (Option Bool) Unit) (q : Machine Bool Unit Unit),
      p.ObservationsLE none q () ∧ q.ObservationsLE () p none ∧
      (∀ s, p.NoBehavior none s ∧ q.NoBehavior () s) ∧
      (∀ initial, (p.parallel peer).SilentDivergence (none, none) initial
        [(false, true), (true, false), (false, false)] ↔ initial = false) ∧
      (∀ s, ¬Nonempty ((q.parallel peer).InfiniteRun ((), none) s)) ∧
      ¬p.ParallelRefines none q () := by
  have finite := needsReset_completed.trans stuck_completed.symm
  refine ⟨needsReset, stuck, isolated_refines finite needsReset_no_run,
    isolated_refines finite.symm stuck_no_run, ?_, assisted_diverges_iff, stuck_with_peer_no_run, ?_⟩
  · intro s
    exact ⟨no_behavior_of needsReset_completed (needsReset_no_run s),
      no_behavior_of stuck_completed (stuck_no_run s)⟩
  · intro h
    have obs := h (.parLeft reset (none : Option Unit) .hole)
    obtain ⟨run, _, _, _⟩ := obs.2.2 false _ assisted_diverges
    exact stuck_with_peer_no_run false ⟨run⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Context
