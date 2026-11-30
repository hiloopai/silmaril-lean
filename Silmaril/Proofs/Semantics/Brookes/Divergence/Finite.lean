module

public import Silmaril.Semantics.Brookes.Divergence.Defs
public import Silmaril.Semantics.Brookes.Iteration.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v w x

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x}

theorem completed_pure (a : A) : (Round.pure (Store := Store) a).completed = Behavior.ret a := by
  apply Behavior.ext
  intro trace result
  simp [Round.completed, Round.pure, Label.Realizes, Behavior.atomic_accepts_iff, Behavior.ret]

theorem completed_atomic (f : Store → Store → A → Prop) :
    (Round.atomic f).completed = Behavior.atomic f := by
  apply Behavior.ext
  intro trace a
  simp only [Round.completed, Behavior.atomic_accepts_iff]
  constructor
  · rintro ⟨s, t, ⟨label, hstep, hreal⟩, hred⟩
    cases label with
    | silent => exact hstep.elim
    | visible edge =>
      change edge = (s, t) at hreal
      subst edge
      exact ⟨s, t, hstep, hred⟩
  · rintro ⟨s, t, hstep, hred⟩
    exact ⟨s, t, ⟨.visible (s, t), hstep, rfl⟩, hred⟩

theorem completed_map (f : A → B) (round : Round Store A) :
    (round.map f).completed = round.completed.mapResult f := by
  apply Behavior.ext
  intro trace b
  change (round.map f).completed.accepts trace b ↔
    ∃ a, round.completed.accepts trace a ∧ f a = b
  simp only [Round.completed, Behavior.atomic_accepts_iff]
  constructor
  · rintro ⟨s, t, ⟨label, ⟨a, hstep, rfl⟩, hreal⟩, hred⟩
    exact ⟨a, ⟨s, t, ⟨label, hstep, hreal⟩, hred⟩, rfl⟩
  · rintro ⟨a, ⟨s, t, ⟨label, hstep, hreal⟩, hred⟩, rfl⟩
    exact ⟨s, t, ⟨label, ⟨a, hstep, rfl⟩, hreal⟩, hred⟩

private theorem completed_map_bind {C : Type*} (round : Round Store A)
    (f : A → B) (k : B → Behavior Store C) :
    (round.map f).completed.bind k = round.completed.bind (fun a => k (f a)) := by
  rw [completed_map, Behavior.mapResult_eq_bind, Behavior.bind_assoc]
  simp only [Function.comp_apply, Behavior.ret_bind]

private def unfoldMachine (m : Machine Store X A) (k : X → Behavior Store A) (x : X) :
    Behavior Store A :=
  match m.inspect x with
  | .inl a => Behavior.ret a
  | .inr round => round.completed.bind k

variable {m : Machine Store X A} {x : X} {trace : Trace Store} {a : A}

private theorem finishes_nonempty (h : m.Finishes x trace a) : trace ≠ [] := by
  cases h <;> simp

private theorem finishes_accepts (h : m.Finishes x trace a) : (m.completed x).accepts trace a :=
  Behavior.generate_accepts (finishes_nonempty h) h

private theorem completed_unfold (m : Machine Store X A) (x : X) :
    m.completed x = unfoldMachine m m.completed x := by
  apply Behavior.ext
  intro trace a
  cases hi : m.inspect x with
  | inl result =>
    simp only [unfoldMachine, hi, Behavior.ret_accepts_iff]
    constructor
    · rintro ⟨_, ⟨_, path⟩, hred⟩
      cases path with
      | done hd s => exact ⟨s, Sum.inl.inj (hd.symm.trans hi), hred⟩
      | step hs => simp [Machine.Steps, hi] at hs
    · rintro ⟨s, rfl, hred⟩
      exact (m.completed x).stable (finishes_accepts (.done hi s)) hred
  | inr round =>
    simp only [unfoldMachine, hi, Behavior.bind_accepts_iff]
    constructor
    · rintro ⟨_, ⟨_, path⟩, hred⟩
      cases path with
      | done hd => rw [hi] at hd; cases hd
      | @step _ next label s t tail _ hs hreal htail =>
        have hround : round.step label next := by simpa [Machine.Steps, hi] using hs
        exact ⟨[(s, t)], tail, next,
          Behavior.atomic_accepts_iff.mpr ⟨s, t, ⟨label, hround, hreal⟩, .refl _⟩,
          finishes_accepts htail, hred⟩
    · rintro ⟨left, right, next, hleft, ⟨raw, ⟨_, htail⟩, hright⟩, hred⟩
      obtain ⟨s, t, ⟨label, hstep, hreal⟩, hleft⟩ := Behavior.atomic_accepts_iff.mp hleft
      have hs : m.Steps x label next := by simpa [Machine.Steps, hi] using hstep
      exact (m.completed x).stable (finishes_accepts (.step hs hreal htail))
        ((hleft.append hright).trans hred)

private theorem completed_le (m : Machine Store X A) (k : X → Behavior Store A)
    (h : ∀ x, unfoldMachine m k x ≤ k x) (x : X) : m.completed x ≤ k x := by
  rintro trace a ⟨_, ⟨hne, path⟩, hred⟩
  apply (k x).stable _ hred
  clear hne hred
  induction path with
  | @done x result hi s =>
    apply h x
    rw [unfoldMachine, hi, Behavior.ret_accepts_iff]
    exact ⟨s, rfl, .refl _⟩
  | @step x next label s t tail result hs hreal _ ih =>
    apply h x
    cases hi : m.inspect x with
    | inl _ => simp [Machine.Steps, hi] at hs
    | inr round =>
      have hstep : round.step label next := by simpa [Machine.Steps, hi] using hs
      rw [unfoldMachine, hi, Behavior.bind_accepts_iff]
      exact ⟨[(s, t)], tail, next,
        Behavior.atomic_accepts_iff.mpr ⟨s, t, ⟨label, hstep, hreal⟩, .refl _⟩, ih, .refl _⟩

theorem completed_once (round : Round Store A) :
    (Machine.once round).completed none = round.completed := by
  rw [completed_unfold]
  change (round.map some).completed.bind (Machine.once round).completed = _
  rw [completed_map_bind]
  have terminal (a : A) : (Machine.once round).completed (some a) = Behavior.ret a :=
    completed_unfold (Machine.once round) (some a)
  simp only [terminal, Behavior.bind_ret]

theorem completed_iterate (seed : Round Store X) (body : X → Round Store (A ⊕ X)) :
    (Machine.iterate seed body).completed none =
      seed.completed.bind (Behavior.iterate fun x => (body x).completed) := by
  let loop := Machine.iterate seed body
  let step := fun x => (body x).completed
  let k : Option (A ⊕ X) → Behavior Store A
    | none => seed.completed.bind (Behavior.iterate step)
    | some (.inl a) => Behavior.ret a
    | some (.inr x) => Behavior.iterate step x
  have fixed (state) : unfoldMachine loop k state = k state := by
    cases state with
    | none =>
      change (seed.map _).completed.bind k = _
      rw [completed_map_bind]
    | some state =>
      cases state with
      | inl a => rfl
      | inr x =>
        change ((body x).map some).completed.bind k = Behavior.iterate step x
        rw [completed_map_bind]
        rw [← congrFun (Behavior.iterate_unfold step) x]
        change _ = (body x).completed.bind (Sum.elim Behavior.ret (Behavior.iterate step))
        congr 1
        funext result
        cases result <;> rfl
  apply le_antisymm
  · exact completed_le loop k (fun state => le_of_eq (fixed state)) none
  · have terminal (a : A) : loop.completed (some (.inl a)) = Behavior.ret a :=
      completed_unfold loop (some (.inl a))
    have continuing (x : X) : loop.completed (some (.inr x)) =
        (body x).completed.bind (Sum.elim Behavior.ret (fun y => loop.completed (some (.inr y)))) := by
      rw [completed_unfold loop (some (.inr x))]
      change ((body x).map some).completed.bind loop.completed = _
      rw [completed_map_bind]
      congr 1
      funext result
      cases result with
      | inl a => exact terminal a
      | inr _ => rfl
    have lower := Behavior.iterate_least step (fun y => loop.completed (some (.inr y)))
      (fun x => le_of_eq (continuing x).symm)
    change _ ≤ loop.completed none
    rw [completed_unfold loop none]
    change _ ≤ (seed.map _).completed.bind loop.completed
    rw [completed_map_bind]
    exact Behavior.bind_mono le_rfl lower

end Silmaril.Proofs.Semantics.Brookes.Divergence
