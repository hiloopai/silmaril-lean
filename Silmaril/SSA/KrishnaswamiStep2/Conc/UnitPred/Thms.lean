module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPred.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

/-- **(c1), for a judgement.**  A typing that is valid in the partial mode, with the predicates of
the model: where its effect has `ro`, `det` or `nb`, the unit of the region has it. -/
theorem CJudg.unit_of_valid {𝓔 : CEffAlg T} {ε : 𝓔.E Γ}
    (h : (CJudg.reg .part L r P ε).ValidSeg (EffSem.std hE hI hW1 hL)) {π : Pred}
    (hπ : (𝓔.fx ε).has π) : CUnitReg π r P :=
  CEffReg.unit h.1 h.2 hπ

end FromEff

end Ref

end SSA.Vff77e904
