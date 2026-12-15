module

public import Silmaril.SSA.Krishnaswami.Ref.Model.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Model 𝔸 S W)

/-- (M0), for values: the denotation is equivariant. -/
theorem val_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : I.env Γ) → I.val v (π • γ) = π • I.val v γ :=
  @proof_val_smul 𝔸 _ _ S W _ I π

end Ref.Model

end SSA
