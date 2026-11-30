module

public import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Defs
import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Proofs

@[expose] public section

namespace Silmaril.Logic.Smt.NelsonOppen.Arrangement

universe u v w

variable {S : Type u} {k : Nat} {Γ : Fin k → S} {A : S → Type v} {B : S → Type w}

/-- The finite matrix test is equivalent to the equivalence laws on each sort fiber. -/
theorem Matrix.valid_iff (m : Matrix Γ) :
    m.Valid ↔ ∀ s, Equivalence (fun i j : Fiber Γ s => m.equal i j = true) :=
  Proofs.valid_iff m

/-- The equality classes of an arrangement at a given sort. -/
def setoid (a : Arrangement Γ) (s : S) : Setoid (Fiber Γ s) where
  r := fun i j => a.equal i j = true
  iseqv := (a.val.valid_iff.mp a.property) s

/-- Assign each variable to its own equality class in the corresponding sort. -/
def classAssignment (a : Arrangement Γ) (i : Fin k) : Quotient (a.setoid (Γ i)) :=
  Quotient.mk _ ⟨i, rfl⟩

private theorem fiberValue_classAssignment (a : Arrangement Γ) {s : S} (i : Fiber Γ s) :
    fiberValue (A := fun t => Quotient (a.setoid t)) a.classAssignment i = Quotient.mk _ i := by
  obtain ⟨i, hi⟩ := i
  subst s
  rfl

/-- Every arrangement is realized on the carriers of its own equality classes. -/
theorem realizes_classAssignment (a : Arrangement Γ) :
    a.Realizes (A := fun s => Quotient (a.setoid s)) a.classAssignment := by
  intro s i j
  rw [fiberValue_classAssignment, fiberValue_classAssignment]
  exact ⟨@Quotient.sound _ (a.setoid s) i j, @Quotient.exact _ (a.setoid s) i j⟩

/-- Every arrangement occurs in the executable enumeration. -/
theorem mem_enumerate [DecidableEq S] (a : Arrangement Γ) : a ∈ enumerate Γ :=
  Proofs.mem_enumerate a

/-- The candidate matrix of an assignment satisfies the equivalence laws. -/
theorem Matrix.ofAssignment_valid (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)] :
    (Matrix.ofAssignment ρ).Valid :=
  Proofs.ofAssignment_valid ρ

/-- Construct the arrangement induced by an assignment with decidable value equality. -/
def ofAssignment (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)] : Arrangement Γ :=
  ⟨Matrix.ofAssignment ρ, Matrix.ofAssignment_valid ρ⟩

/-- The assignment used to construct an arrangement realizes it. -/
theorem realizes_ofAssignment (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)] :
    (ofAssignment ρ).Realizes ρ :=
  fun _ i j => Proofs.ofAssignment_equal ρ i j

/-- Every assignment realizes an arrangement, including on carriers without decidable equality. -/
theorem exists_realizes (ρ : ∀ i, A (Γ i)) : ∃ a : Arrangement Γ, a.Realizes ρ := by
  classical
  exact ⟨ofAssignment ρ, realizes_ofAssignment ρ⟩

/-- Every assignment realizes an arrangement explored by the enumeration. -/
theorem exists_mem_enumerate_realizes [DecidableEq S] (ρ : ∀ i, A (Γ i)) :
    ∃ a ∈ enumerate Γ, a.Realizes ρ :=
  (exists_realizes ρ).imp fun a ha => ⟨mem_enumerate a, ha⟩

/-- The equality bits determine the arrangement. -/
theorem eq_of_equal {a b : Arrangement Γ}
    (h : ∀ (s : S) (i j : Fiber Γ s), a.equal i j = b.equal i j) : a = b :=
  Proofs.eq_of_equal h

/-- An assignment realizes at most one arrangement. -/
theorem eq_of_realizes {a b : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    (ha : a.Realizes ρ) (hb : b.Realizes ρ) : a = b :=
  Proofs.eq_of_realizes ha hb

/-- Distinct arrangements cannot both match a single assignment's equality pattern. -/
theorem not_realizes_of_ne {a b : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    (h : a ≠ b) (ha : a.Realizes ρ) : ¬ b.Realizes ρ :=
  fun hb => h (eq_of_realizes ha hb)

/-- A realized false entry asserts disequality. -/
theorem realizes_diseq {a : Arrangement Γ} {ρ : ∀ i, A (Γ i)} (h : a.Realizes ρ)
    {s : S} (i j : Fiber Γ s) :
    a.equal i j = false ↔ fiberValue ρ i ≠ fiberValue ρ j := by
  change _ ↔ ¬ (fiberValue ρ i = fiberValue ρ j)
  rw [← h s i j]
  cases a.equal i j <;> decide

/-- Assignments realizing a common arrangement have the same sortwise equality pattern. -/
theorem samePattern_of_realizes {a : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    {σ : ∀ i, B (Γ i)} (ha : a.Realizes ρ) (hb : a.Realizes σ) : SamePattern ρ σ :=
  fun s i j => (ha s i j).symm.trans (hb s i j)

/-- Assignments realizing distinct arrangements disagree on the equality pattern. -/
theorem not_samePattern_of_ne {a b : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    {σ : ∀ i, B (Γ i)} (h : a ≠ b) (ha : a.Realizes ρ) (hb : b.Realizes σ) :
    ¬ SamePattern ρ σ :=
  fun hp => h (eq_of_equal fun s i j =>
    Bool.eq_iff_iff.mpr ((ha s i j).trans ((hp s i j).trans (hb s i j).symm)))

/-- Extend the correspondence of the recorded values to sortwise carrier equivalences.
The given equivalences provide the ambient carrier cardinalities. -/
theorem exists_alignedEquiv (ρ : ∀ i, A (Γ i)) (σ : ∀ i, B (Γ i))
    (e : ∀ s, A s ≃ B s) (h : SamePattern ρ σ) :
    ∃ e' : ∀ s, A s ≃ B s, ∀ i, e' (Γ i) (ρ i) = σ i :=
  Proofs.exists_alignedEquiv ρ σ e h

/-- Align two assignments that realize the same arrangement. -/
theorem exists_alignedEquiv_of_realizes {a : Arrangement Γ} {ρ : ∀ i, A (Γ i)}
    {σ : ∀ i, B (Γ i)} (e : ∀ s, A s ≃ B s) (ha : a.Realizes ρ) (hb : a.Realizes σ) :
    ∃ e' : ∀ s, A s ≃ B s, ∀ i, e' (Γ i) (ρ i) = σ i :=
  exists_alignedEquiv ρ σ e (samePattern_of_realizes ha hb)

open Silmaril.Logic.Institution.Examples

variable {Sg : FOL.Signature} {Δ : Fin k → Sg.S} {M : FOL.Structure Sg}
  {ρ : ∀ i, M.carrier (Δ i)}

/-- A selected FOL literal holds exactly when the corresponding equality bit matches the values. -/
theorem holds_literal_iff (a : Arrangement Δ) {s : Sg.S} (i j : Fiber Δ s) :
    (a.literal i j).Holds M ρ ↔ (a.equal i j = true ↔ fiberValue ρ i = fiberValue ρ j) :=
  Proofs.holds_literal_iff a i j

/-- The conjunction of the FOL literals holds exactly when the assignment realizes the arrangement. -/
theorem holds_formula_iff [DecidableEq Sg.S] (a : Arrangement Δ) :
    a.formula.Holds M ρ ↔ a.Realizes ρ :=
  Proofs.holds_formula_iff a

end Silmaril.Logic.Smt.NelsonOppen.Arrangement
