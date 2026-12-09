module

public import Silmaril.Computability.Complexity.Family.Defs

/-! Proofs for `Silmaril.Computability.Complexity.Family.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Computability.Complexity.Family

open Silmaril.Computability.Complexity.ClassSet
open Silmaril.Computability.Complexity.ClassSet.Family

theorem uniformComputable_iff_graph {F : Family} :
    UniformComputable F ↔ ComputablePred (· ∈ graph F) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun m => inferInstanceAs (Decidable (m.unpair.2 ∈ F m.unpair.1)), ?_⟩
    exact (h.comp Computable.unpair).of_eq fun m => decide_eq_decide.2 Iff.rfl
  · rintro ⟨_, h⟩
    refine ⟨fun p => ?_, ?_⟩
    · exact decidable_of_iff (Nat.pair p.1 p.2 ∈ graph F) (by simp [graph])
    · exact (h.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp).of_eq
        fun p => decide_eq_decide.2 (by simp [graph])

theorem UniformComputable.pointwise {F : Family} (h : UniformComputable F) :
    PointwiseComputable F := by
  obtain ⟨_, h⟩ := h
  intro k
  refine ⟨fun n => inferInstanceAs (Decidable ((k, n).2 ∈ F (k, n).1)), ?_⟩
  exact h.comp ((Computable.const k).pair Computable.id)

theorem multiples_uniformComputable : UniformComputable multiples := by
  refine ⟨fun p => inferInstanceAs (Decidable (p.1 ∣ p.2)), ?_⟩
  refine ((Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
    (Primrec.const 0)).to_comp).of_eq fun p => ?_
  simp [multiples, Nat.dvd_iff_mod_eq_zero]

end Silmaril.Proofs.Computability.Complexity.Family
