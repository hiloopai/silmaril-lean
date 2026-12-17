module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs

import Silmaril.Proofs.SSA.RunEffectRules.Guards

/-! Simple sufficient conditions for the local determinacy checks.
No condition on ro or nb through bind or feedback. -/

public section

namespace SSA.RunEffects.Judgment

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {r : CTm T Γ ξ l .reg} {δ : Fx} {t : CTm T Γ ξ l (.lab k)} {N : LTyR T.parts Γ k}

theorem regionSeq_of_tags (ok : δ.det → δ.ro) : RegionSeq r δ :=
  Proofs.regionSeq_of_tags ok

theorem labelSeq_of_tags (ok : ∀ γ e, (N.at γ e).Nonempty → (N.fx e).det → (N.fx e).ro) :
    LabelSeq t N :=
  Proofs.labelSeq_of_tags ok

theorem regionSeq_of_bind (seq : BindLaw T .det) : RegionSeq r δ :=
  Proofs.regionSeq_of_bind seq

theorem labelSeq_of_laws (seq : BindLaw T .det) (loop : IterLaw T .det) :
    LabelSeq t N :=
  Proofs.labelSeq_of_laws seq loop

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop}

/-- With model composition, only the invariant, primitive-law,
deterministic choice and unrestricted uniformity instances need tests. -/
theorem admissible_of_laws (seq : BindLaw T .det) (loop : IterLaw T .det)
    (other : ∀ c a, c = .roInv ∨ c = .law ∨ c = .det ∨ c = .fixUnif →
      R a.flag c → RunOrder.Ref.CStep Sg.lift 𝓔 Ax (RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R) c a → Guard c a) :
    Admissible Sg 𝓔 Ax R :=
  Proofs.admissible_of_laws seq loop other

end SSA.RunEffects.Judgment
