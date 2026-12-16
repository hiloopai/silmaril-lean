module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseLab.Thms

/-!
# Specializing Neel Krishnaswami's interpretation-based erasure to a model

Silmaril additions to *ssa-v2* at `69b13850639d9ae365ce4f883ed3627b6c9ebc0f`.
See `docs/ssa/ssa-v2/krishnaswami-interp-erasure.md`.
-/

public section

namespace SSA.Designated.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {p : S.CTy}

/-- Both erasures compute the same syntax when a model is available. -/
theorem CTm.erased_eq_er (t : CTm T Γ ξ l p) : t.erased = t.er := by
  rfl'

/-- Denotation agrees for regions and labels at every environment. -/
theorem _root_.SSA.Designated.ETm.tree_eq_den (t : ETm 𝒩 Γ l p) : t.tree T = t.den T := by
  rfl'

/-- The extended signature has the same categorical interpretation. -/
theorem ThrModel.labInterp_eq_interp (T : ThrModel I.toInterpretation 𝒩) :
    T.labInterp = T.interp := by
  rfl'

end SSA.Designated.Ref
