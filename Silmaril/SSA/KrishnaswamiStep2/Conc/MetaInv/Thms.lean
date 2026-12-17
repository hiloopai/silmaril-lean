module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaInv.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Step

variable {X : CJudg T 𝓔 → Prop} {c : CRuleD16} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CStep.observe_inv (hc : c.isStr = false) {A : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) ξ.g l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CStep 𝒪 𝓔 Ax X c (.reg μ L (.observe A Q r) P ε)) :
    ∃ (e : Tm S .pure Γ A) (F : CAssn T Γ) (ε₀ : 𝓔.E Γ),
      P = (liftA T (Q.subst e)).star F ∧ ε = 𝓔.seq 𝓔.observe ε₀ ∧
      (∀ γ, (P.sat γ).Nonempty → (Q.fam γ).Functional) ∧
      X (.reg μ L.wk r (((liftA T (Q.subst e)).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε₀)) := by
  cases h with
  | observe μ e hf _ h => exact ⟨e, _, _, rfl, rfl, hf, h⟩
  | _ => exact absurd hc (by decide)

end Step

end Ref

end SSA.Vff77e904
