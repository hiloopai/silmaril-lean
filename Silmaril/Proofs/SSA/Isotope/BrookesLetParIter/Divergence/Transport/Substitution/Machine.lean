module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution

open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

variable {X Y A B : Type} {m : Machine Store X A} {x : X} {a : A} {n : Nat}

private theorem no_step_of_returns {label : Label Store} {y : X}
    (h : m.inspect x = .inl a) (step : m.Steps x label y) : False := by
  simp only [Machine.Steps, h] at step

private theorem active_of_step {label : Label Store} {y : X} (step : m.Steps x label y) :
    ∃ r, m.inspect x = .inr r := by
  cases hm : m.inspect x with
  | inl a => exact (no_step_of_returns hm step).elim
  | inr r => exact ⟨r, rfl⟩

theorem noInfinite (h : SilentReturn m a n x) (s : Store) :
    ¬ Nonempty (m.InfiniteRun x s) := by
  intro ⟨run⟩
  induction n generalizing x s with
  | zero =>
      cases h with
      | done returns => exact no_step_of_returns (run.starts.symm ▸ returns) (run.steps 0)
  | succ n ih =>
      cases h with
      | step _ _ next =>
        let tail : m.InfiniteRun (run.control 1) (run.store 1) :=
          { control := fun i => run.control (i + 1)
            store := fun i => run.store (i + 1)
            label := fun i => run.label (i + 1)
            starts := rfl
            initialStore := rfl
            steps := fun i => run.steps (i + 1)
            realizes := fun i => run.realizes (i + 1) }
        exact ih (next (run.starts ▸ run.steps 0)) _ tail

private theorem finishes_return_value {trace : Trace Store} {b : A}
    (run : m.Finishes x trace b) (h : SilentReturn m a n x) :
    ∃ s, b = a ∧ Reduces [(s, s)] trace := by
  induction run generalizing n with
  | done returned s =>
      cases h with
      | done ha => exact ⟨s, Sum.inl.inj (returned.symm.trans ha), .refl _⟩
      | step enabled _ _ =>
          obtain ⟨_, hs⟩ := enabled
          exact (no_step_of_returns returned hs).elim
  | @step _ _ label s t trace _ hs realized _ ih =>
      cases h with
      | done ha => exact (no_step_of_returns ha hs).elim
      | step _ silent next =>
          obtain ⟨origin, hb, red⟩ := ih (next hs)
          have hl := silent hs
          subst label
          change s = t at realized
          subst t
          exact ⟨origin, hb, red.tail (Rewrite.stutter [] trace s)⟩

private theorem finishes_at_store (h : SilentReturn m a n x) (s : Store) :
    ∃ trace, trace ≠ [] ∧ m.Finishes x trace a ∧ Runs s trace s := by
  induction h with
  | done ha => exact ⟨[(s, s)], by simp, .done ha s, .cons (.nil s)⟩
  | step enabled _ _ ih =>
      obtain ⟨_, hs⟩ := enabled
      obtain ⟨trace, _, path, runs⟩ := ih hs
      exact ⟨(s, s) :: trace, by simp, .step hs rfl path, .cons runs⟩

theorem completed (h : SilentReturn m a n x) : m.completed x = Behavior.ret a := by
  apply Behavior.ext
  intro trace b
  rw [Behavior.ret_accepts_iff]
  constructor
  · rintro ⟨_, ⟨_, path⟩, red⟩
    obtain ⟨s, eq, padding⟩ := finishes_return_value path h
    exact ⟨s, eq, padding.trans red⟩
  · rintro ⟨s, rfl, red⟩
    obtain ⟨raw, hne, path, runs⟩ := finishes_at_store h s
    exact (m.completed x).stable (Behavior.generate_accepts hne path)
      ((runs.reduces_singleton hne).trans red)

theorem observationsLE {q : Machine Store Y A} {y : Y} {k : Nat}
    (hp : SilentReturn m a n x) (hq : SilentReturn q a k y) : m.ObservationsLE x q y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [completed hp, completed hq]
    intro _ _ h
    exact h
  · rintro s _ ⟨run, _⟩
    exact (noInfinite hp s ⟨run⟩).elim
  · rintro s _ ⟨run, _⟩
    exact (noInfinite hp s ⟨run⟩).elim

theorem returning (a : A) : (Lowered.returning a).SilentReturn a 0 :=
  .done rfl

theorem once_pure (a : A) : SilentReturn (Machine.once (Store := Store) (Round.pure a)) a 1 none := by
  refine .step ⟨some a, ⟨a, ⟨rfl, rfl⟩, rfl⟩⟩ ?_ ?_
  · intro label y h
    obtain ⟨_, ⟨hl, _⟩, _⟩ := h
    exact hl
  · intro label y h
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h
    exact .done rfl

private theorem indexed {Y : A → Type} {family : (a : A) → Machine Store (Y a) B}
    {i : A} {x : Y i} {b : B} (h : SilentReturn (family i) b n x) :
    SilentReturn (Machine.indexed family) b n ⟨i, x⟩ := by
  induction h with
  | done h => exact .done (by simp only [Machine.indexed, h, Sum.map_inl, id_eq])
  | @step n x enabled silent next ih =>
      obtain ⟨y, hxy⟩ := enabled
      obtain ⟨r, hr⟩ := active_of_step hxy
      have steps {label z} :
          (Machine.indexed family).Steps ⟨i, x⟩ label z ↔
            ∃ y, (family i).Steps x label y ∧ ⟨i, y⟩ = z := by
        simp only [Machine.Steps, Machine.indexed, hr, Sum.map_inr, Round.map]
      exact .step ⟨⟨i, y⟩, steps.mpr ⟨y, hxy, rfl⟩⟩
        (fun h => let ⟨_, hy, _⟩ := steps.mp h; silent hy)
        (fun h => let ⟨_, hy, e⟩ := steps.mp h; e ▸ ih hy)

private theorem bind_right {Z : Type} {q : Machine Store Y B} {y : Y} {b : B}
    (p : Machine Store Z A) (entry : A → Y) (h : SilentReturn q b n y) :
    SilentReturn (p.bind q entry) b n (.inr y) := by
  induction h with
  | done h => exact .done (by simp only [Machine.bind, h, Sum.map_inl, id_eq])
  | @step n y enabled silent next ih =>
      obtain ⟨z, hyz⟩ := enabled
      obtain ⟨r, hr⟩ := active_of_step hyz
      have steps {label dest} :
          (p.bind q entry).Steps (.inr y) label dest ↔
            ∃ y', q.Steps y label y' ∧ Sum.inr y' = dest := by
        simp only [Machine.Steps, Machine.bind, hr, Sum.map_inr, Round.map]
      exact .step ⟨.inr z, steps.mpr ⟨z, hyz, rfl⟩⟩
        (fun h => let ⟨_, hz, _⟩ := steps.mp h; silent hz)
        (fun h => let ⟨_, hz, e⟩ := steps.mp h; e ▸ ih hz)

private theorem bind_left {q : Machine Store Y B} {entry : A → Y} {b : B} {k : Nat}
    (hp : SilentReturn m a n x) (hq : SilentReturn q b k (entry a)) :
    SilentReturn (m.bind q entry) b (k + 1 + n) (.inl x) := by
  induction hp with
  | @done x h =>
      have steps {label dest} :
          (m.bind q entry).Steps (.inl x) label dest ↔
            label = .silent ∧ dest = .inr (entry a) := by
        simp only [Machine.Steps, Machine.bind, h, Round.pure]
      exact .step ⟨_, steps.mpr ⟨rfl, rfl⟩⟩ (fun h => (steps.mp h).1)
        (fun h => (steps.mp h).2.symm ▸ bind_right m entry hq)
  | @step n x enabled silent next ih =>
      obtain ⟨y, hxy⟩ := enabled
      obtain ⟨r, hr⟩ := active_of_step hxy
      have steps {label dest} :
          (m.bind q entry).Steps (.inl x) label dest ↔
            ∃ x', m.Steps x label x' ∧ Sum.inl x' = dest := by
        simp only [Machine.Steps, Machine.bind, hr, Round.map]
      exact .step ⟨_, steps.mpr ⟨y, hxy, rfl⟩⟩
        (fun h => let ⟨_, hy, _⟩ := steps.mp h; silent hy)
        (fun h => let ⟨_, hy, e⟩ := steps.mp h; e ▸ ih hy)

theorem bind {p : Lowered A} {f : A → Lowered B} {b : B} {k : Nat}
    (hp : p.SilentReturn a n) (hq : (f a).SilentReturn b k) :
    (p.bind f).SilentReturn b (k + 1 + n) :=
  bind_left hp (indexed hq)

theorem parallel {q : Machine Store Y B} {y : Y} {b : B} {k : Nat}
    (hp : SilentReturn m a n x) (hq : SilentReturn q b k y) :
    SilentReturn (m.parallel q) (a, b) (n + k) (x, y) := by
  induction hp generalizing y k with
  | @done x ha =>
      induction hq with
      | done hb => exact .done (by simp only [Machine.parallel, ha, hb])
      | @step k y enabled silent next ih =>
        obtain ⟨z, hyz⟩ := enabled
        refine .step ⟨(x, z), Machine.parallel_steps_iff.mpr (.inr ⟨hyz, rfl⟩)⟩ ?_ ?_
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, _⟩ | ⟨hr, _⟩
          · exact (no_step_of_returns ha hl).elim
          · exact silent hr
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, _⟩ | ⟨hr, he⟩
          · exact (no_step_of_returns ha hl).elim
          · have eq : (x, dest.2) = dest := Prod.ext he.symm rfl
            exact eq ▸ ih hr
  | @step n x ena sila nexta iha =>
      induction hq with
      | @done y hb =>
        obtain ⟨z, hxz⟩ := ena
        refine .step ⟨(z, y), Machine.parallel_steps_iff.mpr (.inl ⟨hxz, rfl⟩)⟩ ?_ ?_
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, _⟩ | ⟨hr, _⟩
          · exact sila hl
          · exact (no_step_of_returns hb hr).elim
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, he⟩ | ⟨hr, _⟩
          · have eq : (dest.1, y) = dest := Prod.ext rfl he.symm
            exact eq ▸ iha hl (.done hb)
          · exact (no_step_of_returns hb hr).elim
      | @step k y enb silb nextb ihb =>
        rw [Nat.succ_add]
        obtain ⟨z, hxz⟩ := ena
        refine .step ⟨(z, y), Machine.parallel_steps_iff.mpr (.inl ⟨hxz, rfl⟩)⟩ ?_ ?_
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, _⟩ | ⟨hr, _⟩
          · exact sila hl
          · exact silb hr
        · intro label dest h
          rcases Machine.parallel_steps_iff.mp h with ⟨hl, he⟩ | ⟨hr, he⟩
          · have eq : (dest.1, y) = dest := Prod.ext rfl he.symm
            exact eq ▸ iha hl (.step enb silb nextb)
          · have eq : (x, dest.2) = dest := Prod.ext he.symm rfl
            have count : n + 1 + k = n + (k + 1) := by omega
            rw [← eq, ← count]
            exact ihb hr

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution
