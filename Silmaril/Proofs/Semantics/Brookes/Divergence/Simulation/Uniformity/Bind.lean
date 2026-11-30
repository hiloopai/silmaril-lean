module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity

open Silmaril.Semantics.Brookes.Divergence
open Machine.WeakSimulation (BindRel)

universe u v w o x y z d r k

variable {Store : Type u} {A : Type v} {A' : Type w} {B : Type o}
  {X : Type x} {Y : Type y} {Z : Type z} {W : Type d}
  {p : Machine Store X A} {q : Machine Store Y A'}
  {m : Machine Store Z B} {n : Machine Store W B}
  {R : A → A' → Prop} {enterP : A → Z} {enterQ : A' → W}

theorem bind_step (first : p.RelSimulation.{u,v,w,x,y,r} q R)
    (next : m.WeakSimulation.{u,o,z,d,k} n)
    (entries : ∀ a b, R a b → ∃ rank, next.relates rank (enterP a) (enterQ b))
    {rank x y target label s t}
    (related : BindRel first.relates next.relates rank x y)
    (hs : (p.bind m enterP).Steps x label target) (hr : label.Realizes s t) :
    ∃ rank' y' log, (q.bind n enterQ).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧ BindRel first.relates next.relates rank' target y' ∧
      (log = [] → Sum.Lex first.decrease next.decrease rank' rank) := by
  cases related with
  | @first rank x y h =>
    cases target with
    | inl x' =>
      obtain ⟨rank', y', log, path, word, rel, dec⟩ :=
        first.step h (Machine.bind_steps_left_iff.mp hs) hr
      have lifted := path.map (q := q.bind n enterQ) Sum.inl
        (fun {_ _ _} step => Machine.bind_steps_left_iff.mpr step)
      exact ⟨.inl rank', .inl y', _, lifted, (Machine.Path.visible_map Sum.inl log).trans word,
        .first rel, fun empty => .inl (dec (List.map_eq_nil_iff.mp empty))⟩
    | inr z =>
      cases hi : p.inspect x with
      | inr round => simp [Machine.bind, Machine.Steps, hi, Round.map] at hs
      | inl a =>
        have dispatch : label = .silent ∧ z = enterP a := by
          simpa [Machine.bind, Machine.Steps, hi, Round.pure] using hs
        rcases dispatch with ⟨rfl, rfl⟩
        change s = t at hr
        subst t
        obtain ⟨b, y', log, path, word, returned, result⟩ := first.returns h hi s
        obtain ⟨rank', rel⟩ := entries a b result
        have lifted := path.map (q := q.bind n enterQ) Sum.inl
          (fun {_ _ _} step => Machine.bind_steps_left_iff.mpr step)
        have dispatch : (q.bind n enterQ).Steps (.inl y') .silent (.inr (enterQ b)) := by
          simp [Machine.bind, Machine.Steps, returned, Round.pure]
        have finish : (q.bind n enterQ).Path (.inl y', s)
            [(.silent, (.inr (enterQ b), s))] (.inr (enterQ b), s) := .cons dispatch rfl (.nil _)
        refine ⟨.inr rank', .inr (enterQ b), _, lifted.append finish, ?_, .next rel, by simp⟩
        rw [Machine.Path.visible_append, Machine.Path.visible_map, word]
        rfl
  | @next rank z y h =>
    cases hi : m.inspect z with
    | inl a => simp [Machine.bind, Machine.Steps, hi] at hs
    | inr round =>
      obtain ⟨z', stepRound, rfl⟩ : ∃ z', round.step label z' ∧ Sum.inr z' = target := by
        simpa [Machine.bind, Machine.Steps, hi, Round.map] using hs
      have step : m.Steps z label z' := by simpa [Machine.Steps, hi] using stepRound
      obtain ⟨rank', y', log, path, word, rel, dec⟩ := next.step h step hr
      have lifted := path.map (q := q.bind n enterQ) Sum.inr
        (fun {_ _ _} step => Machine.bind_steps_right step)
      exact ⟨.inr rank', .inr y', _, lifted, (Machine.Path.visible_map Sum.inr log).trans word,
        .next rel, fun empty => .inr (dec (List.map_eq_nil_iff.mp empty))⟩

theorem bind_returns (first : p.RelSimulation.{u,v,w,x,y,r} q R)
    (next : m.WeakSimulation.{u,o,z,d,k} n) {rank x y b}
    (related : BindRel first.relates next.relates rank x y)
    (returned : (p.bind m enterP).inspect x = .inl b) (s : Store) :
    ∃ y' log, (q.bind n enterQ).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (q.bind n enterQ).inspect y' = .inl b := by
  cases related with
  | @first rank x y h => cases hi : p.inspect x <;> simp [Machine.bind, hi] at returned
  | @next rank z y h =>
    have hi : m.inspect z = .inl b := by
      cases eq : m.inspect z <;> simp [Machine.bind, eq] at returned ⊢
      exact returned
    obtain ⟨y', log, wordPath, word, terminal⟩ := next.returns h hi s
    refine ⟨.inr y', _, wordPath.map Sum.inr (fun {_ _ _} step => Machine.bind_steps_right step),
      (Machine.Path.visible_map Sum.inr log).trans word, ?_⟩
    simp [Machine.bind, terminal]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity
