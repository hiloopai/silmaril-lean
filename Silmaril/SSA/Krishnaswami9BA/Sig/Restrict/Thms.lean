module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Restrict.Part2.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Sig.Restrict.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

open Ref

namespace Ref.ModelD16

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable (I' : ModelD16 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
  (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc)

/-- **(X0), for values.**  The value of the renaming of `v` in the model `I'` is the value of `v`
in the restriction `h*I'`. -/
theorem val_map : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I'.restrict h flip hf loc hl).env Γ) →
    I'.val (v.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h flip hf loc hl).val v γ) :=
  @proof_val_map 𝔸 _ _ S S' W _ I' h flip hf loc hl

end Ref.ModelD16

end SSA
