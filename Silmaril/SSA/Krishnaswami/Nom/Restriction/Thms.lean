module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part4.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Nom.Restriction.Part5

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/Restriction.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type*} [Nominal 𝔸 X]

namespace Res

/-- `supp (νB. x) = supp x ∖ B`. -/
theorem supp_mk (B : Finset 𝔸) (x : X) : supp (mk B x) = supp x \ B :=
  proof_supp_mk B x

/-- Change of representative: the private names can be chosen outside any finite set. -/
theorem exists_rep_disjoint (o : Res 𝔸 X) (S : Finset 𝔸) :
    ∃ (B : Finset 𝔸) (x : X), o = mk B x ∧ Disjoint B S :=
  proof_exists_rep_disjoint o S

end Res

end SSA.Nom
