module

public import Silmaril.SSA.KrishnaswamiCAS.Sig.ModelInterp.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Sig.ThrSig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/ModelInterp.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open Ref

namespace Ref.Model

universe w

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  (I : Model 𝔸 S W) {E : Type} {src trg : E → SSA.Ty S.Base}
  (K : IndexedElgotFreyd.{w} Type)

/-- A model of `S` as an interpretation of `S` with more actions, in an indexed Elgot Freyd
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

end Ref.Model

end SSA.Interpreted
