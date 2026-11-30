module

public import Silmaril.Logic.Smt.NelsonOppen.Composition.Defs
public import Silmaril.Logic.Smt.NelsonOppen.Purification.Thms

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Purification.CompositionProofs

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}

private theorem holds_mapped_iff (out : Purification L R Γ)
    (M : FOL.Structure (L.sum R).toFOL) (τ : ∀ i, M.carrier (out.scope i)) :
    HoldsList M (List.append (α := FOL.Formula (L.sum R).toFOL out.scope)
      (out.left.map (FOL.Formula.map (L.inl R))) (out.right.map (FOL.Formula.map (L.inr R)))) τ ↔
    out.Holds M τ := by
  constructor
  · intro h
    constructor
    · intro φ hφ
      exact (FOL.Formula.holds_map (L.inl R) M φ τ).1
        (h _ (List.mem_append_left _ (List.mem_map_of_mem hφ)))
    · intro ψ hψ
      exact (FOL.Formula.holds_map (L.inr R) M ψ τ).1
        (h _ (List.mem_append_right _ (List.mem_map_of_mem hψ)))
  · intro h φ hφ
    rcases List.mem_append.mp hφ with hl | hr
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hl
      exact (FOL.Formula.holds_map (L.inl R) M ψ τ).2 (h.1 ψ hψ)
    · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hr
      exact (FOL.Formula.holds_map (L.inr R) M ψ τ).2 (h.2 ψ hψ)

theorem sideSat_literals_iff_combinedSat_purify
    (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL))
    (input : List (Literal (L.sum R) Γ)) :
    SideSat (L := L.sum R) (FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U)
      Γ (input.map Literal.toFormula) ↔
    CombinedSat T U (purify input).scope (purify input).left (purify input).right := by
  constructor
  · rintro ⟨M, ρ, hTheory, hInput⟩
    obtain ⟨τ, _, hOut⟩ := (purify_holds_iff M input ρ).1 hInput
    exact ⟨M, τ, hTheory, (holds_mapped_iff (purify input) M τ).2 hOut⟩
  · rintro ⟨M, τ, hTheory, hOut⟩
    exact ⟨M, (purify input).extension.restrict τ, hTheory,
      holds_of_purify M input τ ((holds_mapped_iff (purify input) M τ).1 hOut)⟩

end Silmaril.Logic.Smt.NelsonOppen.Purification.CompositionProofs
