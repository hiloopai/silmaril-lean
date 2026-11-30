module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Thms
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

private theorem round_map_map {A B C : Type} (round : Round Store A) (f : A → B) (g : B → C) :
    (round.map f).map g = round.map (fun a => g (f a)) := by
  apply congrArg Round.mk
  funext label c
  apply propext
  constructor
  · rintro ⟨_, ⟨a, hs, rfl⟩, rfl⟩
    exact ⟨a, hs, rfl⟩
  · rintro ⟨a, hs, rfl⟩
    exact ⟨f a, ⟨a, hs, rfl⟩, rfl⟩

private theorem round_map_pure {A B : Type} (a : A) (f : A → B) :
    (Round.pure (Store := Store) a).map f = Round.pure (f a) := by
  apply congrArg Round.mk
  funext label b
  apply propext
  constructor
  · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, ⟨rfl, rfl⟩, rfl⟩

/-- The right-associated machine retains the first result in its final phase.
The left-associated machine only retains the result used by that phase. -/
private def flattenBind {A B C : Type} (p : Lowered A) (next : A → Lowered B)
    (last : B → Lowered C) :
    (p.bind fun a => (next a).bind last).Control → ((p.bind next).bind last).Control
  | .inl x => .inl (.inl x)
  | .inr ⟨a, .inl y⟩ => .inl (.inr ⟨a, y⟩)
  | .inr ⟨_, .inr z⟩ => .inr z

private theorem flattenBind_inspect {A B C : Type} (p : Lowered A)
    (next : A → Lowered B) (last : B → Lowered C)
    (x : (p.bind fun a => (next a).bind last).Control) :
    ((p.bind next).bind last).machine.inspect (flattenBind p next last x) =
      ((p.bind fun a => (next a).bind last).machine.inspect x).map id
        (Round.map (flattenBind p next last)) := by
  rcases x with x | ⟨a, y | ⟨b, z⟩⟩
  · cases view : p.machine.inspect x with
    | inl a =>
      simp [flattenBind, Lowered.bind, Machine.bind, view, round_map_pure]
      exact (round_map_pure (.inr ⟨a, .inl (next a).entry⟩) (flattenBind p next last)).symm
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, view, round_map_map]
      exact (round_map_map r Sum.inl (flattenBind p next last)).symm
  · cases view : (next a).machine.inspect y with
    | inl b =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_pure]
      exact (round_map_pure (.inr ⟨a, .inr ⟨b, (last b).entry⟩⟩) (flattenBind p next last)).symm
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_map]
      exact (round_map_map r (fun v => .inr ⟨a, .inl v⟩) (flattenBind p next last)).symm
  · cases view : (last b).machine.inspect z with
    | inl c => simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view]
    | inr r =>
      simp [flattenBind, Lowered.bind, Machine.bind, Machine.indexed, view, round_map_map]
      exact (round_map_map r (fun v => .inr ⟨a, .inr ⟨b, v⟩⟩) (flattenBind p next last)).symm

/-- A control map whose inspection exposes exactly the mapped transitions
gives store-uniform simulation in both directions. -/
private theorem simulates_map {A : Type} (p q : Lowered A) (f : p.Control → q.Control)
    (inspect : ∀ x, q.machine.inspect (f x) = (p.machine.inspect x).map id (Round.map f))
    (start : f p.entry = q.entry) : p.MutuallySimulates q := by
  let forward : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine := {
    Rank := Unit
    decrease := fun _ _ => False
    wellFounded := ⟨fun x => .intro x (fun _ h => h.elim)⟩
    relates := fun _ x y => f x = y
    step := by
      rintro _ x _ next label s t rfl hs hr
      have move : q.machine.Steps (f x) label (f next) := by
        cases view : p.machine.inspect x with
        | inl _ => simp only [Machine.Steps, view] at hs
        | inr round =>
          have source : round.step label next := by simpa only [Machine.Steps, view] using hs
          rw [Machine.Steps, inspect, view]
          exact ⟨next, source, rfl⟩
      exact ⟨(), f next, [(label, (f next, t))], .cons move hr (.nil _),
        List.append_nil _, rfl, by simp⟩
    returns := by
      rintro _ x _ a rfl returned s
      exact ⟨f x, [], .nil _, rfl, (inspect x).trans (congrArg _ returned)⟩ }
  let backward : Machine.WeakSimulation.{0, 0, 0, 0, 0} q.machine p.machine := {
    Rank := Unit
    decrease := fun _ _ => False
    wellFounded := ⟨fun x => .intro x (fun _ h => h.elim)⟩
    relates := fun _ y x => f x = y
    step := by
      rintro _ _ x next label s t rfl hs hr
      rw [Machine.Steps, inspect] at hs
      cases view : p.machine.inspect x with
      | inl _ => simp [view] at hs
      | inr round =>
        obtain ⟨z, hz, hz'⟩ : ∃ z, round.step label z ∧ f z = next := by
          simpa [view, Round.map] using hs
        have move : p.machine.Steps x label z := by simpa only [Machine.Steps, view] using hz
        exact ⟨(), z, [(label, (z, t))], .cons move hr (.nil _), List.append_nil _, hz',
          by simp⟩
    returns := by
      rintro _ _ x a rfl returned s
      rw [inspect] at returned
      cases view : p.machine.inspect x with
      | inr _ => simp [view] at returned
      | inl b =>
        have eq : b = a := by simpa [view] using returned
        exact ⟨x, [], .nil _, rfl, eq ▸ view⟩ }
  exact ⟨⟨forward, (), start⟩, ⟨backward, (), start⟩⟩

theorem mutual_bind_assoc {A B C : Type} (p : Lowered A) (next : A → Lowered B)
    (last : B → Lowered C) :
    ((p.bind next).bind last).MutuallySimulates (p.bind fun a => (next a).bind last) := by
  have h := simulates_map _ _ (flattenBind p next last) (flattenBind_inspect p next last) rfl
  exact ⟨h.2, h.1⟩

private theorem bindRight_inspect {A B : Type} (p : Lowered A) (next : A → Lowered B)
    (a : A) (x : (next a).Control) :
    (p.bind next).machine.inspect (.inr ⟨a, x⟩) =
      ((next a).machine.inspect x).map id (Round.map fun y => .inr ⟨a, y⟩) := by
  cases view : (next a).machine.inspect x <;>
    simp [Lowered.bind, Machine.bind, Machine.indexed, view, round_map_map]

private theorem bindRight_steps {A B : Type} (p : Lowered A) (next : A → Lowered B)
    (a : A) (x : (next a).Control) (label : Label Store) (y : (p.bind next).Control) :
    (p.bind next).machine.Steps (.inr ⟨a, x⟩) label y ↔
      ∃ z, (next a).machine.Steps x label z ∧ (Sum.inr ⟨a, z⟩ : (p.bind next).Control) = y := by
  simp only [Machine.Steps, bindRight_inspect]
  cases (next a).machine.inspect x with
  | inl _ => simp
  | inr _ => rfl

private theorem bindLeft_done {A B : Type} (p : Lowered A) (next : A → Lowered B)
    {x : p.Control} {a : A} (view : p.machine.inspect x = .inl a) :
    (p.bind next).machine.inspect (.inl x) = .inr (Round.pure (.inr ⟨a, (next a).entry⟩)) := by
  simp [Lowered.bind, Machine.bind, view]

private theorem bindLeft_silent {A B : Type} (p : Lowered A) (next : A → Lowered B)
    {x y : p.Control} (view : p.machine.inspect x = .inr (Round.pure y)) :
    (p.bind next).machine.inspect (.inl x) = .inr (Round.pure (.inl y)) := by
  simp [Lowered.bind, Machine.bind, view, round_map_pure]

private theorem silentPrefix_path {A B : Type} (p : Lowered A) (next : A → Lowered B)
    {x : p.Control} {n : Nat} {a : A} (h : p.machine.SilentReturn x n a) (s : Store) :
    ∃ log, (p.bind next).machine.Path (.inl x, s) log (.inr ⟨a, (next a).entry⟩, s) ∧
      Machine.Path.visible log = [] := by
  induction h with
  | @done x v view =>
    refine ⟨[(.silent, (.inr ⟨v, (next v).entry⟩, s))], .cons ?_ rfl (.nil _), rfl⟩
    simp [Machine.Steps, bindLeft_done p next view, Round.pure]
    rfl
  | @step x y n value view _ ih =>
    obtain ⟨log, tail, visible⟩ := ih
    refine ⟨(.silent, (.inl y, s)) :: log, .cons ?_ rfl tail, visible⟩
    simp [Machine.Steps, bindLeft_silent p next view, Round.pure]
    rfl

private inductive PrefixRel {A B : Type} (p : Lowered A) (next : A → Lowered B) (a : A) :
    Nat → (p.bind next).Control → (next a).Control → Prop where
  | pending {x : p.Control} {n : Nat} (h : p.machine.SilentReturn x n a) :
      PrefixRel p next a (n + 1) (.inl x) (next a).entry
  | running (x : (next a).Control) : PrefixRel p next a 0 (.inr ⟨a, x⟩) x

private theorem PrefixRel.pathToContinuation {A B : Type} {p : Lowered A}
    {next : A → Lowered B} {a : A} {rank : Nat} {x : (p.bind next).Control}
    {y : (next a).Control} (h : PrefixRel p next a rank x y) (s : Store) :
    ∃ log, (p.bind next).machine.Path (x, s) log (.inr ⟨a, y⟩, s) ∧
      Machine.Path.visible log = [] := by
  cases h with
  | pending h => exact silentPrefix_path p next h s
  | running => exact ⟨[], .nil _, rfl⟩

/-- Consume a finite deterministic silent prefix and its bind dispatch. The
continuation may take arbitrary visible steps, block, or diverge. -/
theorem mutual_bind_silentPrefix {A B : Type} (p : Lowered A) (next : A → Lowered B)
    {n : Nat} {a : A} (h : p.machine.SilentReturn p.entry n a) :
    (p.bind next).MutuallySimulates (next a) := by
  let forward : Machine.WeakSimulation.{0, 0, 0, 0, 0} (p.bind next).machine (next a).machine := {
    Rank := Nat
    decrease := (· < ·)
    wellFounded := Nat.lt_wfRel.wf
    relates := PrefixRel p next a
    step := by
      intro _ _ _ z label s t related hs hr
      cases related with
      | pending initialRun =>
        cases initialRun with
        | done view =>
          have move : label = .silent ∧ z = .inr ⟨a, (next a).entry⟩ := by
            simpa [Machine.Steps, bindLeft_done p next view, Round.pure] using hs
          obtain ⟨rfl, rfl⟩ := move
          cases hr
          exact ⟨0, _, [], .nil _, rfl, .running _, fun _ => Nat.zero_lt_succ _⟩
        | @step x y n returned view tail =>
          have move : label = .silent ∧ z = .inl y := by
            simpa [Machine.Steps, bindLeft_silent p next view, Round.pure] using hs
          obtain ⟨rfl, rfl⟩ := move
          cases hr
          exact ⟨n + 1, _, [], .nil _, rfl, .pending tail, fun _ => Nat.lt_succ_self _⟩
      | running =>
        rename_i y
        obtain ⟨z', move, rfl⟩ := (bindRight_steps p next a y label z).mp hs
        exact ⟨0, z', [(label, (z', t))], .cons move hr (.nil _),
          List.append_nil _, .running _, by simp⟩
    returns := by
      intro _ _ _ b related returned s
      cases related with
      | pending initialRun =>
        cases initialRun with
        | done view => simp [bindLeft_done p next view] at returned
        | step view _ => simp [bindLeft_silent p next view] at returned
      | running =>
        rename_i y
        rw [bindRight_inspect] at returned
        cases view : (next a).machine.inspect y with
        | inl c =>
          have eq : c = b := by simpa [view] using returned
          exact ⟨y, [], .nil _, rfl, eq ▸ view⟩
        | inr _ => simp [view] at returned }
  let backward : Machine.WeakSimulation.{0, 0, 0, 0, 0} (next a).machine (p.bind next).machine := {
    Rank := Nat
    decrease := fun _ _ => False
    wellFounded := ⟨fun x => .intro x (fun _ h => h.elim)⟩
    relates := fun rank y x => PrefixRel p next a rank x y
    step := by
      intro _ y x z label s t related hs hr
      obtain ⟨log, silentPath, visible⟩ := related.pathToContinuation s
      have move : (p.bind next).machine.Steps (.inr ⟨a, y⟩) label (.inr ⟨a, z⟩) :=
        (bindRight_steps p next a y _ _).mpr ⟨z, hs, rfl⟩
      let nextMove : Machine.Move Store (p.bind next).Control := (label, (.inr ⟨a, z⟩, t))
      refine ⟨0, .inr ⟨a, z⟩, log ++ [nextMove], silentPath.append (.cons move hr (.nil _)),
        ?_, .running z, by simp⟩
      rw [Machine.Path.visible_append, visible]
      exact List.append_nil _
    returns := by
      intro _ y x b related returned s
      obtain ⟨log, path, visible⟩ := related.pathToContinuation s
      exact ⟨.inr ⟨a, y⟩, log, path, visible,
        (bindRight_inspect p next a y).trans (congrArg _ returned)⟩ }
  exact ⟨⟨forward, n + 1, .pending h⟩, ⟨backward, n + 1, .pending h⟩⟩

theorem mutual_bind_leftUnit {A B : Type} (a : A) (next : A → Lowered B) :
    ((Lowered.returning a).bind next).MutuallySimulates (next a) :=
  mutual_bind_silentPrefix _ _ (Machine.SilentReturn.returning a)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native
