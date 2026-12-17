module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrder.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {l k : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

/-- **(E5), for a judgement.**  A typing of a region that is valid in the partial mode, with the
predicates of the model, has the effect clause on the order on runs. -/
theorem CJudg.effR_of_valid (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {𝓔 : CEffAlg T}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : (CJudg.reg .part L r P ε).ValidSeg (EffSem.std hE hI hW1 hL)) :
    V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  V4b3f8f5b.SC.CEffReg.toRuns hnb h.1 h.2

/-- The same for a typing of a label term. -/
theorem CJudg.effLabR_of_valid (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {𝓔 : CEffAlg T}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (CJudg.lab (𝓔 := 𝓔) .part L t M).ValidSeg (EffSem.std hE hI hW1 hL)) :
    V4b3f8f5b.SC.CEffLabR L t M :=
  V4b3f8f5b.SC.CEffLab.toRuns hnb h.1 h.2

end FromEff

end Ref

end SSA.Vff77e904
