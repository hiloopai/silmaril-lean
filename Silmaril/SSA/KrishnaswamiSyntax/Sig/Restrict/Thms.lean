module

public import Silmaril.SSA.KrishnaswamiSyntax.Sig.Restrict.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Sig.Restrict

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Restrict.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

open Ref

namespace Ref.Model

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable (I' : Model 𝔸 S' W) (h : Sig.Hom S S') (flip : S.Flip)
  (hf : h.eop flip.op = I'.flip.op) (loc : S.Base) (hl : h.base loc = I'.loc)

/-- **(X0), for values.**  The value of the renaming of `v` in the model `I'` is the value of `v`
in the restriction `h*I'`. -/
theorem val_map : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (γ : (I'.restrict h flip hf loc hl).env Γ) →
    I'.val (v.map h) (EnvDen.toMap h.base I'.base Γ γ) =
      TyDen.toMap h.base I'.base A ((I'.restrict h flip hf loc hl).val v γ) :=
  @proof_val_map 𝔸 _ _ S S' W _ I' h flip hf loc hl

end Ref.Model

end SSA.Interpreted
