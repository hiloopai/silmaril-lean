module

import Silmaril.SSA.KrishnaswamiSyntax.Conc.SafetyOpX.Thms

/-! Recover the framed operation rule from Neel Krishnaswami's exchange clause. -/

namespace SSA.Interpreted.Ref

open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W} {T : ThrModel I} {R : SafeRel T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

example {f : S.EOp} (sp : Spec I f) {fr : Prop} (ho : R.OpXAt (sp.lift T) fr)
    (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hr : R.ValidReg L.wk r ((liftA T (sp.postAt v.lg e)).star F.wk)) :
    R.ValidReg L (.op f v r) ((liftA T (sp.preAt v.lg e)).star F) :=
  SafeRel.ValidReg.op ((R.opXAt_lift_iff sp fr).mp ho) v e hr

end SSA.Interpreted.Ref
