module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqPoolR.Thms

/-! Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqFalseOrder.lean`
at `6b3366834d34a53b474adca390c61f152ba427fc`. See
`docs/ssa/ssa-v2/comparisons/krishnaswami-eq-false-order.md`. -/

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

/-- **An equation of regions derived with the flag `false` is the order on runs**, for a thread
that does not stop, at each part of the precondition: the hypothesis `hEqR` of `CDerOn.effR`.  The
hypotheses are those of `CDerOn.sem_poolR`, and that no action blocks. -/
theorem CDerOn.leRet_eqReg_false {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P)) :
    ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := by
  have h1 : CEqReg (EqSem.ofTEq T hE hI hW1) L r r' P :=
    CDerOn.sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  have h2 := CEqJ.holds_poolR_of_teq hE hI hW1 hnb hL (j := .reg L r r' P) h1
  exact fun γ q hq D hD hqD => (h2 γ q hq D hD hqD).2.2.1

/-- **An equation of label terms derived with the flag `false` is the order on runs**, at each part
of each exit: the hypothesis `hEqL` of `CDerOn.effR`. -/
theorem CDerOn.leRet_eqLab_false {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).SatRun (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M)) :
    ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1 := by
  have h1 : CEqLab (EqSem.ofTEq T hE hI hW1) L t t' M :=
    CDerOn.sem_poolR hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU h
  have h2 := CEqJ.holds_poolR_of_teq hE hI hW1 hnb hL (j := .lab L t t' M) h1
  exact fun γ e q hq D hD hqD => (h2 γ e q hq D hD hqD).2.2.1

end Ref

end SSA.RunOrder

namespace SSA.Ref.CDerOn
export _root_.SSA.RunOrder.Ref.CDerOn (leRet_eqReg_false leRet_eqLab_false)
end SSA.Ref.CDerOn
