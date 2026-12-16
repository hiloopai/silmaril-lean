module

public import Silmaril.SSA.MixedDesignations.Model.Defs
import Silmaril.Proofs.SSA.MixedDesignations.Model

public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} (I : Interpretation 𝔸 B W)

/-- Both releases evaluate an open pure term to the same value.
No new correctness assumption about pure operations is needed. -/
theorem pack_val {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (pack I).val v γ = I.val v γ :=
  Proofs.SSA.MixedDesignations.pack_val I v γ

end Silmaril.SSA.MixedDesignations
