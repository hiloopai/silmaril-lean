module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LeftmostReduction

public section

open Cslib.LambdaCalculus.LocallyNameless.Untyped
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

private abbrev L := Term Nat

/-- A variable-headed application spine, including the variable itself. -/
private inductive Neutral : L → Prop where
  | var (x : Nat) : Neutral (.fvar x)
  | app {f a : L} : Neutral f → Neutral (.app f a)

private theorem neutral_not_abs {t : L} (h : Neutral t) : ¬ t.IsAbs := by
  cases h <;> intro h <;> cases h

private theorem head_or_form {t : L} (h : t.LC) :
    (∃ u, Term.CBN t u) ∨ t.IsAbs ∨ Neutral t := by
  induction h with
  | fvar x => exact .inr (.inr (.var x))
  | abs => exact .inr (.inl (.abs _))
  | app _ ha ih _ =>
    rcases ih with ⟨u, hu⟩ | hf | hf
    · exact .inl ⟨_, .app ha hu⟩
    · cases hf
      exact .inl ⟨_, .base (.beta (by assumption) ha)⟩
    · exact .inr (.inr (.app hf))

private theorem neutral_step {t u : L} {i : Nat}
    (h : Term.BetaAt i t u) (ht : Neutral t) : Neutral u := by
  induction h with
  | outer => cases ht with
    | app hf => exact (neutral_not_abs hf (.abs _)).elim
  | appL _ ih => cases ht with
    | app hf => exact .app (ih hf)
  | appR => cases ht with
    | app hf => exact .app hf
  | abs => cases ht

private theorem nonvar_form_step {t u : L} {i : Nat}
    (h : Term.BetaAt i t u)
    (ht : t.IsAbs ∨ ∃ f a, t = .app f a ∧ Neutral f) :
    u.IsAbs ∨ ∃ f a, u = .app f a ∧ Neutral f := by
  rcases ht with hAbs | ⟨f, a, rfl, hf⟩
  · exact .inl (h.isAbs_r hAbs)
  · right
    cases h with
    | outer => exact (neutral_not_abs hf (.abs _)).elim
    | appL h => exact ⟨_, _, rfl, neutral_step h hf⟩
    | appR => exact ⟨_, _, rfl, hf⟩

private theorem nonvar_form_steps {t u : L}
    (h : Relation.ReflTransGen Term.Leftmost t u)
    (ht : t.IsAbs ∨ ∃ f a, t = .app f a ∧ Neutral f) :
    u.IsAbs ∨ ∃ f a, u = .app f a ∧ Neutral f := by
  induction h with
  | refl => exact ht
  | tail _ h ih => exact nonvar_form_step h ih

private theorem redex_count_pos {t u : L} (h : Term.CBN t u) :
    0 < t.countRedexes := by
  induction h with
  | base h =>
    cases h
    rw [Term.countRedexes_app_abs (.abs _)]; omega
  | @app a f _ _ _ ih =>
    have := Term.countRedexes_app_le f a
    omega

private theorem head_agrees_aux {s t u : L} {i : Nat}
    (h : Term.CBN s t) (hu : Term.BetaAt i s u) (hi : i = 0) : t = u := by
  induction h generalizing i u with
  | base h =>
    cases h
    cases hu with
    | outer => rfl
    | appL => simp [show Term.IsAbs (.abs _) from .abs _] at hi
    | appR => simp [show Term.IsAbs (.abs _) from .abs _] at hi
  | app _ h ih =>
    cases hu with
    | outer => exact (Term.cbn_not_isAbs h (.abs _)).elim
    | appL hu =>
      simp [Term.cbn_not_isAbs h] at hi
      rw [ih hu hi]
    | appR =>
      have := redex_count_pos h
      omega

private theorem head_agrees {s t u : L}
    (h : Term.CBN s t) (hu : Term.Leftmost s u) : t = u :=
  head_agrees_aux h hu rfl

theorem head_to_fvar {t : Term Nat} {x : Nat} (ht : t.LC)
    (h : Relation.ReflTransGen Term.FullBeta t (.fvar x)) :
    Relation.ReflTransGen Term.CBN t (.fvar x) := by
  have hLeft := Term.Leftmost.normalization ht h (show Term.BetaNormal (.fvar x) from rfl)
  clear h
  revert ht
  induction hLeft using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact .refl
  | @head a b hab hrest ih =>
    intro ht
    rcases head_or_form ht with ⟨next, hnext⟩ | hAbs | hNeutral
    · have e := head_agrees hnext hab
      exact .head hnext (e.symm ▸ ih (hab.lc_r ht))
    · have hf := nonvar_form_steps (Relation.ReflTransGen.head hab hrest) (.inl hAbs)
      rcases hf with hf | ⟨_, _, hf, _⟩
      · cases hf
      · cases hf
    · cases hNeutral with
      | var x =>
        have h := hab.to_step (.fvar x)
        cases h with
        | base h => cases h
      | app hf =>
        have hf := nonvar_form_steps (Relation.ReflTransGen.head hab hrest)
          (.inr ⟨_, _, rfl, hf⟩)
        rcases hf with hf | ⟨_, _, hf, _⟩
        · cases hf
        · cases hf

private theorem no_leftmost_normal_of_progress {P : L → Prop} {t u : L}
    (advance : ∀ s, P s → ∃ v, Term.CBN s v ∧ P v)
    (red : Relation.ReflTransGen Term.Leftmost t u) : P t → ¬ u.BetaNormal := by
  induction red using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro ht nf
    obtain ⟨_, step, _⟩ := advance _ ht
    exact Nat.ne_of_gt (redex_count_pos step) nf
  | head hab _ ih =>
    intro ht
    obtain ⟨_, step, hp⟩ := advance _ ht
    exact ih (head_agrees step hab ▸ hp)

/-- A family that can always take one head step within the family has no β-normal form. -/
theorem no_normal_of_head_progress {P : Term Nat → Prop} {t : Term Nat}
    (advance : ∀ s, P s → ∃ u, Term.CBN s u ∧ P u) (ht : P t) :
    ¬ ∃ u, Relation.ReflTransGen Term.FullBeta t u ∧ u.BetaNormal := by
  rintro ⟨u, red, nf⟩
  obtain ⟨v, hv, _⟩ := advance t ht
  exact no_leftmost_normal_of_progress advance (Term.Leftmost.normalization hv.lc_l red nf) ht nf

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
