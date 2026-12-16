module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ModelInterp.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ModelInterp.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open Ref

namespace Ref.Interpretation

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  (I : Interpretation 𝔸 𝒟 W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

/-- Extend an interpretation of `S` to an interpretation of `S` with more actions, in an indexed Elgot Freyd
category over the types.  The actions are given. -/
@[reducible]
def interpExt
    (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base)) :
    Interp (S.addOps E src trg) K where
  base := I.base
  pop p := ↾fun x => tyOf I.base (S.ptrg p) (I.pop p (tyTo I.base (S.psrc p) x))
  eop := eop

variable {K}

variable (eop : (f : S.EOp ⊕ E) → K.Hom ((Sum.elim S.esrc src f).interp I.base)
      ((Sum.elim S.etrg trg f).interp I.base))

/-- The two semantics of a variable agree. -/
theorem var_lift : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → (γ : (I.interpExt K eop).ctx Γ) →
    tyTo I.base A ((I.interpExt K eop).var x.lift γ) = I.var x ((I.interpExt K eop).envTo Γ γ)
  | _ :: _, _, .z, _ => rfl
  | _ :: _, _, .s x, γ => var_lift x γ.1

end Ref.Interpretation

end SSA.Designated
