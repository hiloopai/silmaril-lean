module

import Silmaril.SSA.KrishnaswamiValidity.Generic.Thms

/-! Graded syntax and derivations are available before proving either action law. -/

namespace SSA.Ref.Graded

open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

-- A label can pair two uses of the stoup even for an algebra with no validity witness.
example (e : CEffAlg T) (sg : SpecsD16 I) (ax : CAx9BA T) {Γ : Ctx S} {ξ : Comp Γ}
    {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    CDerOn sg e ax (fun _ _ => True)
      (.lab (ξ := ξ) .part L (.pair .stoup .stoup) (.prod L L)) :=
  CDer.toOn (.pair .part (.stoup .part) (.stoup .part))

-- When the machine agrees with the algebra, the earlier judgments can use the same grades.
example (e : CEffAlg T) (h : e.ActValid) {Γ : Ctx S} (ε : e.E Γ) :
    (e.bundle h).fx ε = e.fx ε := rfl

end SSA.Ref.Graded
