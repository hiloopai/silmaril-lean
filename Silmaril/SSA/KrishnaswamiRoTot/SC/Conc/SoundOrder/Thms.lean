module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.SoundOrder

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundOrder.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem CDerOn.effR {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hRo : CRule.NoRo R)
    (hEqR : ∀ b, R b .eqEffectReg → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P) →
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1)
    (hEqL : ∀ b, R b .eqEffectLab → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
      {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      CDerOn Sg.lift 𝓔 Ax R (.eqLab b L t t' M) →
      ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
        supp q.1 ⊆ D → Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ∧ j.Eff :=
  CDerOn.proof_effR hE hI hW1 hL hSg h𝓔 hnb hRo hEqR hEqL h

section Corollaries

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hRo : CRule.NoRo R) (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)

include hE hI hW1 hL hSg h𝓔 hnb hRo hR hR'

theorem CDerOn.reg_effR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  (CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

theorem CDerOn.lab_effR {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo (fun h => (hR h).elim)
    (fun h => (hR' h).elim) h).2

end Corollaries

end SSA.V029ee33c.Ref
