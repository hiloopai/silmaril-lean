module

public import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Defs
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Setoid.Basic

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Arrangement.Proofs

universe u v w

variable {S : Type u} {k : Nat} {Γ : Fin k → S} {A : S → Type v} {B : S → Type w}

theorem valid_iff (m : Matrix Γ) :
    m.Valid ↔ ∀ s, Equivalence (fun i j : Fiber Γ s => m.equal i j = true) := by
  constructor
  · intro h s
    refine ⟨fun i => h.1 i.val, fun {i j} hij => ?_, fun {i j l} hij hjl => ?_⟩
    · exact (h.2.1 ⟨(i.val, j.val), i.property.trans j.property.symm⟩).symm.trans hij
    · obtain ⟨i, hi⟩ := i
      subst s
      exact h.2.2 i j l hij hjl
  · intro h
    refine ⟨fun i => (h (Γ i)).refl ⟨i, rfl⟩, fun p => ?_, fun i j l h₁ h₂ => ?_⟩
    · let i : Fiber Γ (Γ p.val.2) := ⟨p.val.1, p.property⟩
      let j : Fiber Γ (Γ p.val.2) := ⟨p.val.2, rfl⟩
      exact Bool.eq_iff_iff.mpr ⟨(h _).symm (x := i) (y := j), (h _).symm (x := j) (y := i)⟩
    · exact (h (Γ i)).trans (x := ⟨i, rfl⟩) (y := j) (z := l) h₁ h₂

theorem mem_enumerate [DecidableEq S] (a : Arrangement Γ) : a ∈ enumerate Γ :=
  Fintype.complete a

theorem ofAssignment_equal (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)]
    {s : S} (i j : Fiber Γ s) :
    (Matrix.ofAssignment ρ).equal i j = true ↔ fiberValue ρ i = fiberValue ρ j := by
  obtain ⟨j, hj⟩ := j
  subst s
  exact decide_eq_true_iff

theorem ofAssignment_valid (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)] :
    (Matrix.ofAssignment ρ).Valid := by
  refine (valid_iff _).mpr fun s => ⟨fun i => ?_, fun {i j} h => ?_, fun {i j l} h₁ h₂ => ?_⟩
  · exact (ofAssignment_equal ρ i i).mpr rfl
  · exact (ofAssignment_equal ρ j i).mpr ((ofAssignment_equal ρ i j).mp h).symm
  · exact (ofAssignment_equal ρ i l).mpr
      (((ofAssignment_equal ρ i j).mp h₁).trans ((ofAssignment_equal ρ j l).mp h₂))

theorem eq_of_equal {a b : Arrangement Γ}
    (h : ∀ (s : S) (i j : Fiber Γ s), a.equal i j = b.equal i j) : a = b := by
  apply Subtype.ext
  funext p
  exact h (Γ p.val.2) ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩

theorem eq_of_realizes {a b : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    (ha : a.Realizes ρ) (hb : b.Realizes ρ) : a = b :=
  eq_of_equal fun s i j => Bool.eq_iff_iff.mpr ((ha s i j).trans (hb s i j).symm)

theorem mem_pairs [DecidableEq S] (p : Pair Γ) : p ∈ pairs Γ := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [pairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨i, j, dite_eq_left h⟩

open Silmaril.Logic.Institution.Examples

variable {Sg : FOL.Signature} {Δ : Fin k → Sg.S} {M : FOL.Structure Sg}
  {ρ : ∀ i, M.carrier (Δ i)}

private theorem eval_fiberTerm {s : Sg.S} (i : Fiber Δ s) :
    (fiberTerm i : EQ.Term Sg.toSignature Δ s).eval M.toAlgebra ρ = fiberValue ρ i := by
  obtain ⟨i, hi⟩ := i
  subst s
  rfl

theorem holds_literal_iff (a : Arrangement Δ) {s : Sg.S} (i j : Fiber Δ s) :
    (a.literal i j).Holds M ρ ↔ (a.equal i j = true ↔ fiberValue ρ i = fiberValue ρ j) := by
  unfold literal
  cases a.equal i j <;> simp [FOL.Formula.Holds, eval_fiberTerm]

private theorem holds_foldr_iff (a : Arrangement Δ) (ps : List (Pair Δ)) :
    ((ps.foldr
      (fun p tail => FOL.Formula.and (a.literal ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩) tail)
      .tt).Holds M ρ) ↔
    ∀ p ∈ ps, (a.literal ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩).Holds M ρ := by
  induction ps with
  | nil => simp [FOL.Formula.Holds]
  | cons p ps ih => simp [FOL.Formula.Holds, ih]

theorem holds_formula_iff [DecidableEq Sg.S] (a : Arrangement Δ) :
    a.formula.Holds M ρ ↔ a.Realizes ρ := by
  rw [formula, holds_foldr_iff]
  constructor
  · intro h s i j
    obtain ⟨j, hj⟩ := j
    subst s
    let p : Pair Δ := ⟨(i.val, j), i.property⟩
    exact (holds_literal_iff a i ⟨j, rfl⟩).mp (h p (mem_pairs p))
  · intro h p _
    exact (holds_literal_iff a _ _).mpr (h (Δ p.val.2) ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩)

theorem exists_alignedEquiv (ρ : ∀ i, A (Γ i)) (σ : ∀ i, B (Γ i))
    (e : ∀ s, A s ≃ B s) (h : SamePattern ρ σ) :
    ∃ e' : ∀ s, A s ≃ B s, ∀ i, e' (Γ i) (ρ i) = σ i := by
  have alignSort (s : S) :
      ∃ e' : A s ≃ B s, ∀ i : Fiber Γ s, e' (fiberValue ρ i) = fiberValue σ i := by
    -- Both valuations embed the same finite set of classes in the target carrier.
    let classes := Setoid.ker (fun i : Fiber Γ s => fiberValue ρ i)
    let left : Quotient classes → B s :=
      Quotient.lift (fun i => e s (fiberValue ρ i)) (fun _ _ h => congrArg (e s) h)
    let right : Quotient classes → B s :=
      Quotient.lift (fun i => fiberValue σ i) (fun i j hij => (h s i j).mp hij)
    have hl : Function.Injective left := by
      intro x y
      induction x using Quotient.inductionOn with | h i =>
      induction y using Quotient.inductionOn with | h j =>
      exact fun hij => Quotient.sound ((e s).injective hij)
    have hr : Function.Injective right := by
      intro x y
      induction x using Quotient.inductionOn with | h i =>
      induction y using Quotient.inductionOn with | h j =>
      exact fun hij => Quotient.sound ((h s i j).mpr hij)
    obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair left right hl hr
    exact ⟨(e s).trans p, fun i => hp (Quotient.mk classes i)⟩
  exact ⟨fun s => (alignSort s).choose, fun i => (alignSort (Γ i)).choose_spec ⟨i, rfl⟩⟩

end Silmaril.Logic.Smt.NelsonOppen.Arrangement.Proofs
