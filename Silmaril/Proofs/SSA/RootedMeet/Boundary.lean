module

public import Silmaril.SSA.RootedMeet.Defs
import Silmaril.Proofs.SSA.RootedMeet.Rename

/-! Two-edge paths to the other side of a partition when one root stabilizes the domain. -/

public noncomputable section
namespace SSA.RootedMeet.Proofs

open Nom Ref SepAlg SSA.Std RecordBasis RecordObstruction BasePreservation.Visibility
open Relation (ReflTransGen)

variable {N : Type} [DecidableEq N] {D P : Set (Heap N)} {x : N} {p q w : Heap N}

private theorem flip (h : Edge D p q) : Edge D q p := by
  obtain ⟨hp, hq, w, f, g, j, k⟩ := h
  exact ⟨hq, hp, w, g, f, k, j⟩

private theorem reverse (h : ReflTransGen (Edge D) p q) : ReflTransGen (Edge D) q p := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (flip step)

private def ReachesBoundary (D P : Set (Heap N)) (w : Heap N) : Prop :=
  w ∈ D ∧ ∃ p, ((p ∈ D ∧ p ∈ P) ∧ ∃ q, (q ∈ D ∧ q ∉ P) ∧ Compatible p q) ∧
    ReflTransGen (Edge D) p w

private theorem from_edge (edge : Edge D p q) (diff : p ∈ P ↔ q ∉ P)
    (hw : w ∈ D) (back : ReflTransGen (Edge D) p w) : ReachesBoundary D P w := by
  by_cases h : p ∈ P
  · exact ⟨hw, p, ⟨⟨edge.1, h⟩, q, ⟨edge.2.1, diff.mp h⟩, edge.2.2⟩, back⟩
  · have k : q ∈ P := by tauto
    exact ⟨hw, q, ⟨⟨edge.2.1, k⟩, p, ⟨edge.1, h⟩, (flip edge).2.2⟩, back.head (flip edge)⟩

theorem across_iff [Infinite N] (stable : ∀ (π : FinPerm N), π x = x → ∀ r ∈ D, π • r ∈ D) :
    Across D P w ↔ (w ∈ D ∧ ∃ p, ((p ∈ D ∧ p ∈ P) ∧ ∃ q, (q ∈ D ∧ q ∉ P) ∧ Compatible p q) ∧
      ReflTransGen (Edge D) p w) := by
  constructor
  · rintro ⟨r, q, a, b, ne⟩
    by_cases c : w ∈ P ↔ r ∉ P
    · exact from_edge a c a.1 .refl
    · exact from_edge b (by tauto) a.1 (.single (flip a))
  · rintro ⟨hw, p, ⟨⟨hp, pP⟩, q, ⟨hq, qP⟩, c⟩, path⟩
    by_cases h : w ∈ P
    · obtain ⟨r, i, j⟩ := (path_iff_two stable hw hq).mp ((reverse path).tail ⟨hp, hq, c⟩)
      exact ⟨r, q, i, j, iff_of_true h qP⟩
    · obtain ⟨r, i, j⟩ := (path_iff_two stable hw hp).mp (reverse path)
      exact ⟨r, p, i, j, iff_of_false h (not_not.mpr pP)⟩

end SSA.RootedMeet.Proofs
