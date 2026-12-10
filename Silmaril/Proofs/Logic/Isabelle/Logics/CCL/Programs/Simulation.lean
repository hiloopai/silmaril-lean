module

public import Silmaril.Logic.Isabelle.Logics.CCL.Programs.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL

open Silmaril.Logic.Isabelle.Logics.CCL

variable {s t u : Term} {v w : Value}

theorem deterministic (h : Eval t v) (k : Eval t w) : v = w := by
  induction h generalizing w with
  | bit | pair | lam => cases k; rfl
  | app _ _ ih ih' =>
    cases k with
    | app h₁ h₂ => cases ih h₁; exact ih' h₂
  | cases _ _ ih ih' =>
    cases k with
    | cases h₁ h₂ => cases ih h₁; exact ih' h₂

theorem value_eval (v : Value) : Eval v.term v := by cases v <;> constructor

theorem bot_diverges : Diverges Term.bot := by
  suffices ∀ {t v}, Eval t v → t ≠ Term.bot from fun _ h => this h rfl
  intro t v h
  induction h with
  | app hf _ _ ih =>
    intro e
    cases e
    cases hf
    exact ih rfl
  | bit | pair | lam | cases => intro e; cases e

variable {R S T : Term → Term → Prop}

theorem matches_mono (h : ∀ x y, R x y → S x y) (m : Matches R v w) : Matches S v w := by
  cases v <;> cases w <;> simp only [Matches] at *
  all_goals first | assumption | exact ⟨h _ _ m.1, h _ _ m.2⟩ | exact fun x => h _ _ (m x)

theorem compose {z : Value} (h : ∀ x y z, R x y → S y z → T x z)
    (a : Matches R v w) (b : Matches S w z) : Matches T v z := by
  cases v <;> cases w <;> cases z <;> simp only [Matches] at *
  all_goals
    first
    | exact a.trans b
    | exact ⟨h _ _ _ a.1 b.1, h _ _ _ a.2 b.2⟩ | exact fun x => h _ _ _ (a x) (b x)

theorem forward_mono (h : ∀ x y, R x y → S x y) (k : Forward R s t) : Forward S s t := by
  intro v e
  obtain ⟨w, f, m⟩ := k v e
  exact ⟨w, f, matches_mono h m⟩

theorem unfold_po (h : Below s t) : Forward Below s t := by
  obtain ⟨R, k, h⟩ := h
  exact forward_mono (fun _ _ a => ⟨R, k, a⟩) (k _ _ h)

theorem fold_po (h : Forward Below s t) : Below s t :=
  ⟨Forward Below, fun _ _ k => forward_mono (fun _ _ => unfold_po) k, h⟩

theorem refl (t : Term) : Below t t := by
  refine ⟨Eq, ?_, rfl⟩
  rintro _ _ rfl v h
  exact ⟨v, h, by cases v <;> simp [Matches]⟩

theorem trans (a : Below s t) (b : Below t u) : Below s u := by
  refine ⟨fun x z => ∃ y, Below x y ∧ Below y z, ?_, t, a, b⟩
  rintro _ _ ⟨_, a, b⟩ v e
  obtain ⟨w, f, m⟩ := unfold_po a v e
  obtain ⟨z, g, n⟩ := unfold_po b w f
  exact ⟨z, g, compose (fun _ y _ h k => ⟨y, h, k⟩) m n⟩

theorem matches_refl (v : Value) : Matches Below v v := by cases v <;> simp [Matches, refl]

theorem both (a : Below s t) (b : Below t s) :
    Forward (fun x y => Below x y ∧ Below y x) s t := by
  intro v e
  obtain ⟨w, f, m⟩ := unfold_po a v e
  obtain ⟨v', e', n⟩ := unfold_po b w f
  cases deterministic e e'
  refine ⟨w, f, ?_⟩
  cases v <;> cases w <;> simp only [Matches] at *
  all_goals first | assumption | exact ⟨⟨m.1, n.1⟩, ⟨m.2, n.2⟩⟩ | exact fun x => ⟨m x, n x⟩

theorem eq_iff : Equiv s t ↔ Below s t ∧ Below t s := by
  constructor
  · rintro ⟨R, k, h⟩
    exact ⟨⟨R, fun x y a => (k x y a).1, h⟩,
      ⟨Function.swap R, fun x y a => (k y x a).2, h⟩⟩
  · intro h
    exact ⟨fun x y => Below x y ∧ Below y x,
      fun _ _ k => ⟨both k.1 k.2, forward_mono (fun _ _ a => And.symm a) (both k.2 k.1)⟩, h⟩

theorem equiv_of_eval (h : ∀ v, Eval s v ↔ Eval t v) : Equiv s t :=
  eq_iff.mpr ⟨fold_po (fun v e => ⟨v, (h v).mp e, matches_refl v⟩),
    fold_po (fun v e => ⟨v, (h v).mpr e, matches_refl v⟩)⟩

theorem eq_bot_iff : Equiv t Term.bot ↔ Diverges t := by
  refine ⟨fun h v e => ?_, fun h => equiv_of_eval fun v => iff_of_false (h v) (bot_diverges v)⟩
  obtain ⟨w, f, _⟩ := unfold_po (eq_iff.mp h).1 v e
  exact bot_diverges w f

theorem app_beta (b : Body) (e x : Term) : Equiv (.app (.lam b e) x) (b.call e x) := by
  apply equiv_of_eval
  intro v
  refine ⟨?_, .app (.lam b e)⟩
  intro h
  cases h with
  | app f k => cases f; exact k

theorem case_beta (v : Value) (d e : Term) (p l : Body) (c : Term) :
    Equiv (.cases v.term d e p l c) (v.select d e p l c) := by
  apply equiv_of_eval
  intro w
  refine ⟨?_, .cases (value_eval v)⟩
  intro h
  cases h with
  | cases h k => cases deterministic (value_eval v) h; exact k

theorem apply_iff (f x : Term) : Eval (.app f x) v ↔ Eval (f.applyDef x) v := by
  constructor
  · intro h
    cases h with
    | app hf k => exact .cases hf (.app (.lam _ _) k)
  · intro h
    cases h with
    | @cases _ _ _ _ _ _ w _ hf k =>
      cases w with
      | bit b => cases b <;> exact (bot_diverges _ k).elim
      | pair => exact (bot_diverges _ k).elim
      | lam b c =>
        change Eval (.app (.lam b c) x) v at k
        cases k with
        | app hg e => cases hg; exact .app hf e

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL
