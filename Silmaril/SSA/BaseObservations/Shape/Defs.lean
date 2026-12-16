module

public import Silmaril.SSA.Conservativity.Thms

/-! Syntactic nonuse of ghost variables in Neel Krishnaswami's
sequential λ_lab, theory §1.2. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.BaseObservations.Shape

open Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Δ Γ : Ctx S} {A : S.Ty}

/-- Only variables of the retained context occur in this pure value. -/
def ValueIn (ρ : Ren Δ Γ) (v : Tm S .pure Γ A) : Prop :=
  ∃ u : Tm S .pure Δ A, u.ren ρ = v

/-- Ordinary binders extend the retained context. Ghost binders extend
only the original context. Assertions can use all variables. -/
def Uses : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    RTm I Γ l p → {Δ : Ctx S} → Ren Δ Γ → Prop
  | _, _, _, .stoup, _, _ => True
  | _, _, _, .fst t, _, ρ => Uses t ρ
  | _, _, _, .snd t, _, ρ => Uses t ρ
  | _, _, _, .pair t s, _, ρ => Uses t ρ ∧ Uses s ρ
  | _, _, _, .top, _, _ => True
  | _, _, _, .lam r, _, ρ => Uses r ρ.lift
  | _, _, _, .fix s t, _, ρ => Uses s ρ ∧ Uses t ρ
  | _, _, _, .app t v, _, ρ => Uses t ρ ∧ ValueIn ρ v
  | _, _, _, .let_ v r, _, ρ => ValueIn ρ v ∧ Uses r ρ.lift
  | _, _, _, .op _ v r, _, ρ => ValueIn ρ v ∧ Uses r ρ.lift
  | _, _, _, .letpair v r, _, ρ => ValueIn ρ v ∧ Uses r ρ.lift.lift
  | _, _, _, .case v r s, _, ρ => ValueIn ρ v ∧ Uses r ρ.lift ∧ Uses s ρ.lift
  | _, _, _, .abort v, _, ρ => ValueIn ρ v
  | _, _, _, .slet t u, _, ρ => Uses t ρ ∧ Uses u ρ
  | _, _, _, .inhale _ _ r, _, ρ => Uses r (ρ.comp Ren.wk)
  | _, _, _, .exhale _ _ r, _, ρ => Uses r (ρ.comp Ren.wk)
  | _, _, _, .observe _ _ r, _, ρ => Uses r (ρ.comp Ren.wk)
  | _, _, _, .new r, _, ρ => Uses r (ρ.comp Ren.wk)
  | _, _, _, .par _ _ _, _, _ => False

end SSA.BaseObservations.Shape
