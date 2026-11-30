module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Return

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
  {Z : A → Type z}

private abbrev extension (p : Machine Store X A) (tail : (a : A) → Machine Store (Z a) B)
    (entry : (a : A) → Z a) :=
  p.bind (Machine.indexed tail) (fun a => ⟨a, entry a⟩)

-- While the scheduler runs, the budget includes dispatch and the entire tail.
-- After dispatch, the budget is exactly the remaining deterministic tail length.
private inductive Rel (p : Machine Store X A) (q : Machine Store Y B) (control : X ≃ Y)
    (tail : (a : A) → Machine Store (Z a) B) (entry : (a : A) → Z a) (n : Nat) :
    Nat → (X ⊕ Sigma Z) → Y → Prop where
  | running (x : X) : Rel p q control tail entry n (n + 1) (.inl x) (control x)
  | returning {k x y b} (ret : q.inspect y = .inl b)
      (path : (extension p tail entry).SilentReturn x k b) :
      Rel p q control tail entry n k x y

private theorem silentReturn_path {p : Machine Store X A} {x : X} {n : Nat} {a : A}
    (h : p.SilentReturn x n a) (s : Store) :
    ∃ x' log, p.Path (x, s) log (x', s) ∧ Machine.Path.visible log = [] ∧
      p.inspect x' = .inl a := by
  induction h with
  | done h => exact ⟨_, [], .nil _, rfl, h⟩
  | @step x next n a h _ ih =>
    obtain ⟨x', log, path, visible, ret⟩ := ih
    have hs : p.Steps x .silent next := by simp [Machine.Steps, h, Round.pure]
    exact ⟨x', _, .cons hs rfl path, by simpa [Machine.Path.visible, Label.trace] using visible, ret⟩

private def forward {p : Machine Store X A} {q : Machine Store Y B} {control : X ≃ Y}
    {result : A → B} {tail : (a : A) → Machine Store (Z a) B}
    {entry : (a : A) → Z a} {n : Nat} (iso : p.ControlIso q control result)
    (total : ∀ a, (tail a).SilentReturn (entry a) n (result a)) :
    (extension p tail entry).WeakSimulation q where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := Rel p q control tail entry n
  step := by
    intro k x y dest label s t hrel hs hstore
    cases hrel with
    | running x =>
      cases hp : p.inspect x with
      | inl a =>
        have dispatch : label = .silent ∧ dest = .inr ⟨a, entry a⟩ := by
          simpa [extension, Machine.Steps, Machine.bind, hp, Round.pure] using hs
        rcases dispatch with ⟨rfl, rfl⟩
        have eq : s = t := hstore
        subst t
        exact ⟨n, control x, [], .nil _, rfl,
          .returning ((iso.returns x _).mpr ⟨a, hp, rfl⟩)
            (bind_silentReturn_right (indexed_silentReturn (total a))),
          fun _ => Nat.lt_succ_self n⟩
      | inr round =>
        have action : ∃ x', round.step label x' ∧ Sum.inl x' = dest := by
          simpa [extension, Machine.Steps, Machine.bind, hp, Round.map] using hs
        obtain ⟨x', hstep, rfl⟩ := action
        have hstep' : p.Steps x label x' := by simpa [Machine.Steps, hp] using hstep
        exact ⟨n + 1, control x', _, .cons ((iso.steps x x' label).mp hstep') hstore (.nil _),
          by simp [Machine.Path.visible], .running x', by simp⟩
    | returning ret path =>
      cases path with
      | done h => simp [Machine.Steps, h] at hs
      | @step x next k b h tail =>
        have action : label = .silent ∧ dest = next := by
          simpa [Machine.Steps, h, Round.pure] using hs
        rcases action with ⟨rfl, rfl⟩
        have eq : s = t := hstore
        subst t
        exact ⟨k, y, [], .nil _, rfl, .returning ret tail, fun _ => Nat.lt_succ_self k⟩
  returns := by
    intro k x y b hrel h s
    cases hrel with
    | running x => cases hp : p.inspect x <;> simp [extension, Machine.bind, hp] at h
    | returning ret path =>
      cases path with
      | done h' =>
        have eq := Sum.inl.inj (h'.symm.trans h)
        exact ⟨y, [], .nil _, rfl, eq ▸ ret⟩
      | step h' => rw [h'] at h; contradiction

private def reverse {p : Machine Store X A} {q : Machine Store Y B} {control : X ≃ Y}
    {result : A → B} {tail : (a : A) → Machine Store (Z a) B}
    {entry : (a : A) → Z a} {n : Nat} (iso : p.ControlIso q control result)
    (total : ∀ a, (tail a).SilentReturn (entry a) n (result a)) :
    q.WeakSimulation (extension p tail entry) where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates k y x := Rel p q control tail entry n k x y
  step := by
    intro k y x dest label s t hrel hs hstore
    cases hrel with
    | running x =>
      let x' := control.symm dest
      have hd : control x' = dest := control.apply_symm_apply dest
      have hp := (iso.steps x x' label).mpr (hd ▸ hs)
      exact ⟨n + 1, .inl x', _, .cons (Machine.bind_steps_left_iff.mpr hp) hstore (.nil _),
        by simp [Machine.Path.visible], hd ▸ Rel.running x', by simp⟩
    | returning ret => simp [Machine.Steps, ret] at hs
  returns := by
    intro k y x b hrel h s
    cases hrel with
    | running x =>
      obtain ⟨a, hp, rfl⟩ := (iso.returns x b).mp h
      exact silentReturn_path (bind_silentReturn (.done hp) (total a)) s
    | returning ret path =>
      have eq := Sum.inl.inj (ret.symm.trans h)
      exact silentReturn_path (eq ▸ path) s

/-- The typed continuation implements the result map after the scheduler
returns, so dispatch and the continuation may be matched by empty paths. -/
theorem compare_return_extension {p : Machine Store X A} {q : Machine Store Y B}
    {control : X ≃ Y} {result : A → B} (iso : p.ControlIso q control result)
    {tail : (a : A) → Machine Store (Z a) B} {entry : (a : A) → Z a} {n : Nat}
    (total : ∀ a, (tail a).SilentReturn (entry a) n (result a)) (x : X) :
    let p' := p.bind (Machine.indexed tail) (fun a => ⟨a, entry a⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} p' q, ∃ k, sim.relates k (.inl x) (control x)) ∧
      (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} q p', ∃ k, sim.relates k (control x) (.inl x)) :=
  ⟨⟨forward iso total, n + 1, .running x⟩, ⟨reverse iso total, n + 1, .running x⟩⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws
