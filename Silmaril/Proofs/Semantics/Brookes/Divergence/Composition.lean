module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Finite

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Z : Type z}

private theorem unfold_active {host : Machine Store Z B} {embed : X → Z}
    {k : Z → Behavior Store B} {x : X} {round : Round Store X}
    (hi : host.inspect (embed x) = .inr (round.map embed)) :
    unfoldMachine host k (embed x) = round.completed.bind (fun next => k (embed next)) := by
  simp only [unfoldMachine, hi, completed_map_bind]

private theorem completed_active_bind {part : Machine Store X A} {x : X}
    {round : Round Store X} (hi : part.inspect x = .inr round) (k : A → Behavior Store B) :
    (part.completed x).bind k = round.completed.bind (fun next => (part.completed next).bind k) := by
  simp only [completed_unfold part x, unfoldMachine, hi, Behavior.bind_assoc]

private theorem unfold_silent {host : Machine Store Z B} {x next : Z}
    (hi : host.inspect x = .inr (Round.pure next)) (k : Z → Behavior Store B) :
    unfoldMachine host k x = k next := by
  simp only [unfoldMachine, hi, Round.completed_pure, Behavior.ret_bind]

/-- A phase can finish and then supply any word accepted by its continuation.
Its last identity transition can be inserted immediately before that word. -/
private theorem phase_le (part : Machine Store X A) (host : Machine Store Z B) (embed : X → Z)
    (k : A → Behavior Store B)
    (active : ∀ x round, part.inspect x = .inr round →
      host.inspect (embed x) = .inr (round.map embed))
    (returns : ∀ x a, part.inspect x = .inl a → k a ≤ host.completed (embed x)) (x : X) :
    (part.completed x).bind k ≤ host.completed (embed x) := by
  intro word b h
  obtain ⟨_, tail, a, ⟨raw, ⟨hne, path⟩, hraw⟩, htail, hword⟩ := Behavior.bind_accepts_iff.mp h
  apply (host.completed (embed x)).stable _ ((hraw.append_right tail).trans hword)
  clear h hne hraw hword
  induction path with
  | @done x a hi s =>
    exact (host.completed (embed x)).stable (returns x a hi htail)
      ((Reduces.refl tail).tail (.stutter [] tail s))
  | @step x next label s t pre a hs hreal _ ih =>
    cases hi : part.inspect x with
    | inl a => simp [Machine.Steps, hi] at hs
    | inr round =>
      rw [completed_unfold host (embed x), unfold_active (active x round hi)]
      exact Behavior.bind_accepts_iff.mpr ⟨[(s, t)], pre ++ tail, next,
        Behavior.atomic_accepts_iff.mpr
          ⟨s, t, ⟨label, by simpa [Machine.Steps, hi] using hs, hreal⟩, .refl _⟩,
        ih htail, .refl _⟩

theorem completed_returning (a : A) :
    (Machine.returning (Store := Store) a).completed () = Behavior.ret a :=
  completed_unfold _ ()

theorem completed_indexed {Y : A → Type y} (family : (a : A) → Machine Store (Y a) B)
    (a : A) (x : Y a) : (Machine.indexed family).completed ⟨a, x⟩ = (family a).completed x := by
  let host := Machine.indexed family
  let k := fun (state : Sigma Y) => (family state.1).completed state.2
  have active (a : A) (x : Y a) (round) (hi : (family a).inspect x = .inr round) :
      host.inspect ⟨a, x⟩ = .inr (round.map (Sigma.mk a)) := by
    simp [host, Machine.indexed, hi]
  apply le_antisymm
  · apply completed_le host k _ ⟨a, x⟩
    rintro ⟨a, x⟩
    apply le_of_eq
    unfold k
    rw [completed_unfold (family a) x]
    cases hi : (family a).inspect x with
    | inl b => simp [unfoldMachine, host, Machine.indexed, hi]
    | inr round => rw [unfold_active (active a x round hi), unfoldMachine, hi]
  · rw [← Behavior.bind_ret ((family a).completed x)]
    apply phase_le (family a) host (Sigma.mk a) Behavior.ret (active a)
    intro x b hi
    rw [completed_unfold host ⟨a, x⟩]
    simp [unfoldMachine, host, Machine.indexed, hi]

theorem completed_bind {Y : Type y} (first : Machine Store X A) (next : Machine Store Y B)
    (entry : A → Y) (x : X) :
    (first.bind next entry).completed (.inl x) =
      (first.completed x).bind (fun a => next.completed (entry a)) := by
  let host := first.bind next entry
  let right := fun y => next.completed y
  let k : X ⊕ Y → Behavior Store B
    | .inl x => (first.completed x).bind (fun a => right (entry a))
    | .inr y => right y
  have leftActive (x : X) (round) (hi : first.inspect x = .inr round) :
      host.inspect (.inl x) = .inr (round.map Sum.inl) := by
    simp [host, Machine.bind, hi]
  have rightActive (y : Y) (round) (hi : next.inspect y = .inr round) :
      host.inspect (.inr y) = .inr (round.map Sum.inr) := by
    simp [host, Machine.bind, hi]
  have right_le (y : Y) : right y ≤ host.completed (.inr y) := by
    change next.completed y ≤ _
    rw [← Behavior.bind_ret (next.completed y)]
    apply phase_le next host Sum.inr Behavior.ret rightActive
    intro y b hi
    rw [completed_unfold host (.inr y)]
    simp [unfoldMachine, host, Machine.bind, hi]
  have dispatch (x : X) (a : A) (hi : first.inspect x = .inl a) :
      host.inspect (.inl x) = .inr (Round.pure (.inr (entry a))) := by
    simp [host, Machine.bind, hi]
  apply le_antisymm
  · apply completed_le host k _ (.inl x)
    intro state
    apply le_of_eq
    cases state with
    | inl x =>
      cases hi : first.inspect x with
      | inl a =>
        rw [unfold_silent (dispatch x a hi)]
        change _ = (first.completed x).bind _
        rw [completed_unfold first x, unfoldMachine, hi, Behavior.ret_bind]
      | inr round =>
        rw [unfold_active (leftActive x round hi)]
        exact (completed_active_bind hi _).symm
    | inr y =>
      change _ = next.completed y
      rw [completed_unfold next y]
      cases hi : next.inspect y with
      | inl b => simp [unfoldMachine, host, Machine.bind, hi]
      | inr round => rw [unfold_active (rightActive y round hi), unfoldMachine, hi]
  · apply phase_le first host Sum.inl (fun a => right (entry a)) leftActive
    intro x a hi
    rw [completed_unfold host (.inl x), unfold_silent (dispatch x a hi)]
    exact right_le (entry a)

theorem completed_feedback {Y : A → Type y}
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a)
    (a : A) :
    (Machine.feedback body entry).completed ⟨a, entry a⟩ =
      Behavior.iterate (fun a => (body a).completed (entry a)) a := by
  let loop := Machine.feedback body entry
  let step := fun a => (body a).completed (entry a)
  let k := fun (s : Sigma Y) => ((body s.1).completed s.2).bind
    (Sum.elim Behavior.ret (Behavior.iterate step))
  have active (a : A) (x : Y a) (round) (hi : (body a).inspect x = .inr round) :
      loop.inspect ⟨a, x⟩ = .inr (round.map (Sigma.mk a)) := by
    simp [loop, Machine.feedback, hi]
  have returns (a : A) (x : Y a) (b : B) (hi : (body a).inspect x = .inl (.inl b)) :
      loop.inspect ⟨a, x⟩ = .inl b := by
    simp [loop, Machine.feedback, hi]
  have dispatch (a : A) (x : Y a) (next : A) (hi : (body a).inspect x = .inl (.inr next)) :
      loop.inspect ⟨a, x⟩ = .inr (Round.pure ⟨next, entry next⟩) := by
    simp [loop, Machine.feedback, hi]
  have entry_eq (a : A) : k ⟨a, entry a⟩ = Behavior.iterate step a :=
    congrFun (Behavior.iterate_unfold step) a
  apply le_antisymm
  · change loop.completed ⟨a, entry a⟩ ≤ Behavior.iterate step a
    rw [← entry_eq a]
    apply completed_le loop k _ ⟨a, entry a⟩
    rintro ⟨a, x⟩
    apply le_of_eq
    cases hi : (body a).inspect x with
    | inl value =>
      cases value with
      | inl b =>
        change _ = ((body a).completed x).bind _
        rw [unfoldMachine, returns a x b hi, completed_unfold (body a) x, unfoldMachine, hi,
          Behavior.ret_bind]
        rfl
      | inr next =>
        rw [unfold_silent (dispatch a x next hi), entry_eq]
        change _ = ((body a).completed x).bind _
        rw [completed_unfold (body a) x, unfoldMachine, hi, Behavior.ret_bind]
        rfl
    | inr round =>
      rw [unfold_active (active a x round hi)]
      exact (completed_active_bind hi _).symm
  · apply Behavior.iterate_least step (fun a => loop.completed ⟨a, entry a⟩) _ a
    intro a
    apply phase_le (body a) loop (Sigma.mk a) _ (active a) _ (entry a)
    intro x result hi
    rw [completed_unfold loop ⟨a, x⟩]
    cases result with
    | inl b => rw [unfoldMachine, returns a x b hi]; exact le_rfl
    | inr next => rw [unfold_silent (dispatch a x next hi)]; exact le_rfl

theorem completed_iterateMachines {Y : A → Type y} (seed : Machine Store X A)
    (body : (a : A) → Machine Store (Y a) (B ⊕ A)) (entry : (a : A) → Y a) (x : X) :
    (seed.iterateMachines body entry).completed (.inl x) =
      (seed.completed x).bind (Behavior.iterate fun a => (body a).completed (entry a)) := by
  rw [Machine.iterateMachines, completed_bind]
  simp only [completed_feedback]

theorem bind_steps_left_iff {Y : Type y} {first : Machine Store X A}
    {next : Machine Store Y B} {entry : A → Y} {x x' : X} {label : Label Store} :
    (first.bind next entry).Steps (.inl x) label (.inl x') ↔ first.Steps x label x' := by
  cases hi : first.inspect x with
  | inl a => simp [Machine.Steps, Machine.bind, hi, Round.pure]
  | inr round => simp [Machine.Steps, Machine.bind, hi, Round.map]

theorem bind_steps_right {Y : Type y} {first : Machine Store X A}
    {next : Machine Store Y B} {entry : A → Y} {y y' : Y} {label : Label Store}
    (h : next.Steps y label y') :
    (first.bind next entry).Steps (.inr y) label (.inr y') := by
  cases hi : next.inspect y with
  | inl b => simp [Machine.Steps, hi] at h
  | inr round => exact (by
      simpa [Machine.Steps, Machine.bind, hi, Round.map] using
        (show ∃ z, round.step label z ∧ Sum.inr z = (Sum.inr y' : X ⊕ Y) from
          ⟨y', by simpa [Machine.Steps, hi] using h, rfl⟩))

theorem feedback_steps_body {Y : A → Type y}
    {body : (a : A) → Machine Store (Y a) (B ⊕ A)} {entry : (a : A) → Y a}
    {a : A} {x x' : Y a} {label : Label Store} (h : (body a).Steps x label x') :
    (Machine.feedback body entry).Steps ⟨a, x⟩ label ⟨a, x'⟩ := by
  cases hi : (body a).inspect x with
  | inl value => simp [Machine.Steps, hi] at h
  | inr round =>
    simp only [Machine.Steps, Machine.feedback, hi, Round.map]
    exact ⟨x', by simpa [Machine.Steps, hi] using h, rfl⟩

theorem prefix_mapControl {Y : Type y} {part : Machine Store X A}
    {host : Machine Store Y B} {x : X} {initial : Store} (run : part.InfiniteRun x initial)
    (embed : X → Y)
    (step : ∀ ⦃x label next⦄, part.Steps x label next → host.Steps (embed x) label (embed next))
    (n : Nat) : (run.mapControl embed step).prefix n = run.prefix n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Machine.InfiniteRun.prefix, ih]; rfl

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition
