module

public import Silmaril.SSA.KrishnaswamiEqFalseOrder.Conc.EqFalseOrder.Thms

/-! Silmaril corollaries of Neel Krishnaswami's earlier
`CDerOn.eq_sound_poolR_inner`. The imported header retains his
original statements with their outer-rule hypotheses. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
include hE hI hW1 hnb hL hSg h𝓔 hAx

/-- The inner region equation alone needs no assumptions on outer rules. -/
theorem CDerOn.leRet_eqReg_inner {R : Bool → CRuleD16 → Prop}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  let eq := CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h
  fun γ q hq D hD hqD => (eq γ q hq D hD hqD).2.2.1

/-- The inner label equation alone needs no assumptions on outer rules. -/
theorem CDerOn.leRet_eqLab_inner {R : Bool → CRuleD16 → Prop}
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 :=
  let eq := CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .lab L t t' M) h
  fun γ e q hq D hD hqD => (eq γ e q hq D hD hqD).2.2.1

end Ref

end SSA.RunOrder
