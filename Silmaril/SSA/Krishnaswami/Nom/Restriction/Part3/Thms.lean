module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Restriction.Part3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

/-- The action on representatives respects the equivalence: conjugate the witness. -/
theorem resRel_smul (π : FinPerm 𝔸) {p q : Finset 𝔸 × X} (h : ResRel p q) :
    ResRel (p.1.map π.toEmbedding, π • p.2) (q.1.map π.toEmbedding, π • q.2) :=
  proof_resRel_smul π h

instance : SMul (FinPerm 𝔸) (Res 𝔸 X) where
  smul π := Quotient.map (sa := resSetoid 𝔸 X) (sb := resSetoid 𝔸 X)
    (fun p => (p.1.map π.toEmbedding, π • p.2)) fun _ _ h => resRel_smul π h

@[simp]
theorem smul_mk (π : FinPerm 𝔸) (B : Finset 𝔸) (x : X) :
    π • mk B x = mk (B.map π.toEmbedding) (π • x) :=
  rfl

instance : MulAction (FinPerm 𝔸) (Res 𝔸 X) where
  one_smul o := by
    induction o using Res.ind with
    | h B x => rw [smul_mk, one_smul, proof_map_one]
  mul_smul π σ o := by
    induction o using Res.ind with
    | h B x => rw [smul_mk, smul_mk, smul_mk, mul_smul, proof_map_mul]

/-- `νC`, on `N X`: `νC. (νB. x) = ν(C ∪ B). x`. -/
def nu (C : Finset 𝔸) : Res 𝔸 X → Res 𝔸 X :=
  Quotient.map (sa := resSetoid 𝔸 X) (sb := resSetoid 𝔸 X) (fun p => (C ∪ p.1, p.2))
    (by exact proof_resRel_union C)

@[simp]
theorem nu_mk (C B : Finset 𝔸) (x : X) : nu C (mk B x) = mk (C ∪ B) x := rfl

end Res

end SSA.Nom
