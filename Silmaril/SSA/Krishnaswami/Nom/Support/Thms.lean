module

public import Silmaril.SSA.Krishnaswami.Nom.Support.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Support.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Support.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} {X Y : Type*}

section Supp

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem supp_smul_subset {π : FinPerm 𝔸} {x : X} {a : 𝔸} (ha : a ∈ supp (π • x)) :
    π⁻¹ a ∈ supp x :=
  proof_supp_smul_subset ha

/-- (P2) `supp (π • x) = π (supp x)`. -/
theorem mem_supp_smul {π : FinPerm 𝔸} {x : X} {a : 𝔸} : a ∈ supp (π • x) ↔ π⁻¹ a ∈ supp x := by
  refine ⟨supp_smul_subset, fun h => ?_⟩
  have h' : π⁻¹ a ∈ supp (π⁻¹ • π • x) := by rwa [inv_smul_smul]
  simpa using supp_smul_subset h'

end Supp

section Prod

variable [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- (P4) `supp (x, y) = supp x ∪ supp y`. -/
theorem supp_prod (x : X) (y : Y) : supp (𝔸 := 𝔸) (x, y) = supp x ∪ supp y :=
  proof_supp_prod x y

/-- The support of a name is that name. -/
theorem supp_name (a : 𝔸) : supp (𝔸 := 𝔸) a = {a} :=
  proof_supp_name a

end Prod

end SSA.Nom
