module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.SoundOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- **Soundness for the effect clause on the order on runs.**  A judgement derivable with rules `R`
that have no `ro-inv` has its safety clause in the moded relation with validity on runs, and, if it is
a typing, the effect clause on the order on runs at its effect. -/
theorem CDerOn.effR {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hRo : ∀ b, ¬ R b .roInv)
    (hEqR : R false .eqEffectReg → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P) →
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1)
    (hEqL : R false .eqEffectLab → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
      {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M) →
      ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
        supp q.1 ⊆ D → SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ∧ j.Eff :=
  CDerOn.proof_effR hE hI hW1 hL hSg h𝓔 hnb hRo hEqR hEqL h

section Corollaries

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg h𝓔 hnb hRo hR hR'

/-- **A typed region has the effect clause on the order on runs**, for rules without `ro-inv` and
`eq-effect`, in either mode. -/
theorem CDerOn.reg_effR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  (CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

/-- **A typed label term has the effect clause on the order on runs**, at each exit. -/
theorem CDerOn.lab_effR {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

end Corollaries

end Ref

end SSA.Vff77e904
