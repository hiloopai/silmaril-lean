module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Restrict.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Sig.Restrict

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open Ref

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {𝒟' : S'.BaseDes} {W : Type}
  [NomSepAlg 𝔸 W]

variable (I' : Model 𝔸 𝒟' W) (h : Sig.Hom S S') (𝒟 : S.BaseDes)
  (hf : h.eop 𝒟.flip.op = I'.flip.op) (hl : h.base 𝒟.loc = I'.loc)

/-- **(X0), for values.**  The value of the renaming of `v` in the model `I'` is the value of `v`
in the restriction `h*I'`. -/
theorem val_map : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I'.restrict h 𝒟 hf hl).env Γ) →
    I'.val (v.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h 𝒟 hf hl).val v γ) :=
  @proof_val_map 𝔸 _ _ S S' 𝒟' W _ I' h 𝒟 hf hl

end Ref.Model

end SSA.Designated
