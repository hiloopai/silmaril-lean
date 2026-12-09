module

public import Silmaril.Computability.Complexity.Set
public import Silmaril.Computability.Complexity.SetComputable

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Computability.Complexity

theorem P_subset_EXPTIME : P ⊆ EXPTIME := by
  intro L member
  exact p_subset_exptime member

theorem mem_coNP_iff_compl_mem_NP {L : NatSet} : L ∈ coNP ↔ Lᶜ ∈ NP := by
  simp [coNP, Complexity.coNP]

theorem PSPACE_complement {L : NatSet} (member : L ∈ PSPACE) : Lᶜ ∈ PSPACE :=
  pspace_complement member

theorem PBits_subset_EXPTIMEBits : PBits ⊆ EXPTIMEBits :=
  fun _ member => P_subset_EXPTIME member

theorem PBytes_subset_EXPTIMEBytes : PBytes ⊆ EXPTIMEBytes :=
  fun _ member => P_subset_EXPTIME member

end Silmaril.Computability.Complexity.ClassSet
