module

public import Silmaril.Logic.Tableau.Propositional.Defs
import Mathlib.Tactic.Tauto

@[expose] public section

namespace Silmaril.Proofs.Logic.Tableau.Propositional

open Silmaril.Logic.Institution.Examples.PL (Formula room)
open Silmaril.Logic.SAT.Institution (Literal)
open Silmaril.Logic.Tableau.Propositional

variable {P : Type}

theorem next_iff (v : P → Prop) (b : Branch P) : b.next.Holds v ↔ b.Holds v := by
  classical
  obtain ⟨pending, literals⟩ := b
  cases pending with
  | nil => simp [Branch.next, Step.Holds, Branch.Holds]
  | cons head rest =>
    obtain ⟨formula, sign⟩ := head
    cases formula <;> cases sign <;>
      simp [Branch.next, Step.Holds, Branch.Holds, SignedFormula.Holds, Formula.eval,
        Literal.evalWith] <;> tauto

private theorem clash_iff [DecidableEq P] (literals : List (Literal P)) :
    hasClash literals = true ↔
      ∃ l ∈ literals, l.positive = true ∧
        ∃ r ∈ literals, r.positive = false ∧ r.atom = l.atom := by
  simp [hasClash, List.any_eq_true]

theorem atomic_unsatisfiable_iff [DecidableEq P] (literals : List (Literal P)) :
    hasClash literals = true ↔ (∀ v, ¬ (Step.atomic literals).Holds v) := by
  rw [clash_iff]
  constructor
  · rintro ⟨l, hl, hpos, r, hr, hneg, heq⟩ v hv
    have hp := hv l hl
    have hn := hv r hr
    simp [Literal.evalWith, hpos] at hp
    simp [Literal.evalWith, hneg, heq] at hn
    exact hn hp
  · intro h
    by_contra noClash
    let v (p : P) := ∃ l ∈ literals, l.positive = true ∧ l.atom = p
    apply h v
    intro l hl
    cases hs : l.positive with
    | true => simpa [Literal.evalWith, hs] using (show v l.atom from ⟨l, hl, hs, rfl⟩)
    | false =>
      simp only [Literal.evalWith, hs, Bool.false_eq_true, ite_false]
      rintro ⟨r, hr, hpos, heq⟩
      exact noClash ⟨r, hr, hpos, l, hl, hs, heq.symm⟩

theorem check_sound [DecidableEq P] {b : Branch P} {c : Certificate}
    (h : c.check b = true) : b.Unsatisfiable := by
  induction c generalizing b with
  | close =>
    intro v hv
    have hs := (next_iff v b).2 hv
    cases hn : b.next <;> rw [hn] at hs <;> simp [Certificate.check, hn] at h
    · exact hs
    · exact (atomic_unsatisfiable_iff _).1 h v hs
  | step child ih =>
    intro v hv
    have hs := (next_iff v b).2 hv
    cases hn : b.next <;> rw [hn] at hs <;> simp [Certificate.check, hn] at h
    exact ih h v hs
  | split left right ihLeft ihRight =>
    intro v hv
    have hs := (next_iff v b).2 hv
    cases hn : b.next <;> rw [hn] at hs <;> simp [Certificate.check, hn] at h
    exact hs.elim (ihLeft h.1 v) (ihRight h.2 v)

theorem unsatisfiable_ofEntailment_iff (Γ : List (Formula P)) (φ : Formula P) :
    (Branch.ofEntailment Γ φ).Unsatisfiable ↔ (room P).Entails {ψ | ψ ∈ Γ} φ := by
  classical
  have branch_iff (v : P → Prop) : (Branch.ofEntailment Γ φ).Holds v ↔
      (¬ φ.eval v) ∧ (∀ ψ ∈ Γ, Formula.eval v ψ) := by
    simp [Branch.ofEntailment, Branch.Holds, SignedFormula.Holds]
  constructor
  · intro h M hΓ
    by_contra hφ
    exact h M.down ((branch_iff M.down).2 ⟨hφ, hΓ⟩)
  · intro h v hv
    obtain ⟨hφ, hΓ⟩ := (branch_iff v).1 hv
    exact hφ (h (ULift.up v) hΓ)

end Silmaril.Proofs.Logic.Tableau.Propositional
