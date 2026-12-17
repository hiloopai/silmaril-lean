module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/TotClSound.lean` at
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
  {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem proof_scTotCl_roInvTotAtR (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : SafeRel.RoInvTotAtR (V5f8fd950.Ref.scTotCl T) :=
  fun hv he hro hlf φ => V99f14096.Ref.scTotCl_roInvAtR hE hI hW1 hL hlf hv he hro φ

theorem CDerOn.proof_soundIn_totCl (E : Bool → SSA.SC.EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V8360033b.SC.EqSemRuns.DetSoundOrderIn (E b) (V5f8fd950.Ref.scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.SemIn (V5f8fd950.Ref.scRunsTotClSafety hE hI hW1 hL hSg) E :=
  CDerOn.soundIn (V5f8fd950.Ref.scRunsTotClSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU
    hUN (fun _ => V4b3f8f5b.Ref.scRuns_roInvAtR hW1) (fun _ => proof_scTotCl_roInvTotAtR hE hI hW1 hL)
    (V933cfb5a.Ref.scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg) h

theorem CDerOn.proof_sound (E : Bool → SSA.SC.EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (E b) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → V8360033b.SC.EqSemRuns.DetSoundOrderIn (E b) (V5f8fd950.Ref.scTotCl T))
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : V933cfb5a.Ref.CJudg.Sem E j :=
  (V933cfb5a.Ref.CJudg.semIn_scRunsTotCl hE hI hW1 hL hSg).1
    (CDerOn.proof_soundIn_totCl E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN h)

section Pool

variable {R : Bool → CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → V8360033b.SC.EqSemRuns.SatOrderIn (SSA.SC.EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax (V5f8fd950.Ref.scTotCl T) b)
  (hU : ∀ b, R b .fixUnif → (SSA.SC.EqSemRuns.pool T hE hI hW1 hL).Unif)

include hSg h𝓔 hnb hLaw hU

theorem CDerOn.proof_sem_pool {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    V933cfb5a.Ref.CJudg.Sem (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) j :=
  CDerOn.proof_sound (fun _ => SSA.SC.EqSemRuns.pool T hE hI hW1 hL) hE hI hW1 hL hSg h𝓔 hnb hLaw
    (fun _ _ => SSA.SC.EqSemRuns.pool_inOrder hE hI hW1 hL)
    (fun _ _ => V933cfb5a.SC.EqSemRuns.pool_detSoundOrderIn_totCl hE hI hW1 hL hnb) hU
    (fun _ _ => SSA.SC.EqSemRuns.pool_unifN T hE hI hW1 hL) h

end Pool

end SSA.V029ee33c.Ref
