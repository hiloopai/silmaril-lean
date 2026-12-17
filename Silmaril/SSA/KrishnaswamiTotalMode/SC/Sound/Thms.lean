module

public import Silmaril.SSA.KrishnaswamiTotalMode.SC.Judg.Thms
public import Silmaril.SSA.KrishnaswamiTotalSound.Conc.TotClSound.Thms

/-!
[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/{SoundRunsOrder,TotClSound}.lean`
at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.

The selected rule set determines the obligations at each flag. In the
hereditary reading the pool supplies determinism. In the level-indexed
reading the generic pool theorem still takes a determinism premise.
-/

public section

namespace SSA.TotalMode

namespace SC.EqSemRuns

export SSA.Vff77e904.SC.EqSemRuns (SatOrder)
export SSA.V4b3f8f5b.SC.EqSemRuns (DetSoundOrder)
export SSA.V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)

end SC.EqSemRuns

namespace Ref

open Designated Designated.Ref Designated.SC
open SSA.TotalMode.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

namespace CDerOn

export SSA.Va743ddf4.Ref.CDerOn (reg_valid lab_valid eqReg_pool)
export SSA.V8360033b.Ref.CDerOn (soundIn)
export SSA.Vaa55df56.Ref.CDerOn (soundIn_totCl)

/-- Krishnaswami's previous joint theorem, with level-indexed law and determinism premises. -/
alias sound_lvl := SSA.V8360033b.Ref.CDerOn.sound

/-- The level-indexed pool theorem retains the explicit determinism premise. -/
alias sem_pool_lvl := SSA.Va743ddf4.Ref.CDerOn.sem_pool

/-- The previous total region result concludes `CValidRegT` and the effect on runs. -/
alias regT_valid_lvl := SSA.Va743ddf4.Ref.CDerOn.regT_valid

/-- Hereditary joint soundness. The effect rules require order inclusion at
their premise flag. The two uniformity rules have separate obligations. -/
theorem sound (E : Bool → EqSemRuns T) {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : CJudg.Sem E j :=
  (CJudg.semIn_scRunsTotCl hE hI hW1 hL hSg).1
    (soundIn_totCl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h)

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → SatOrderIn (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

/-- Pool equality supplies order inclusion, hereditary determinism and the restricted uniformity rule. -/
theorem sem_pool {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    CJudg.Sem (fun _ => EqSemRuns.pool T hE hI hW1 hL) j :=
  sound _ hE hI hW1 hL hSg h𝓔 hnb hLaw (fun _ _ => EqSemRuns.pool_inOrder hE hI hW1 hL)
    (fun _ _ => Vaa55df56.SC.EqSemRuns.pool_detSoundOrderIn_totCl hE hI hW1 hL hnb) hU
    (fun _ _ => EqSemRuns.pool_unifN T hE hI hW1 hL) h

/-- A total region has hereditary validity and the stated predicates on the order on runs. -/
theorem regT_valid {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L r P ε)) :
    (scTotCl T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε) :=
  sem_pool hE hI hW1 hL hSg h𝓔 hnb hLaw hU h

end CDerOn
end Ref
end SSA.TotalMode
