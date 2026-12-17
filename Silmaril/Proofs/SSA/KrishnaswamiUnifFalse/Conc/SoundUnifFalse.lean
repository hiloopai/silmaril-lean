module

public import Silmaril.SSA.KrishnaswamiUnifFalse.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Conc.TotClSound.Thms

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundUnifFalse.lean`
at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`, with Claude Opus 5.5.
The historical Silmaril spelling of the source pool is `EqSem.poolR`.
-/

public section

namespace SSA.Vc89fc0e2.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw
open V029ee33c.Ref (CJudg CEffAlg CRule CDerOn CStep)
open V8360033b.SC.EqSemRuns (SatOrderIn DetSoundOrderIn)
open V8360033b.Ref.Safety.Moded (ToRunsPart)
open V4b3f8f5b.Ref.SafeRel (RoInvAtR)
open Nom SepAlg
open scoped Pointwise ProdAlg
open V029ee33c.Ref.SafeRel (RoInvTotAtR)
open V933cfb5a.Ref (scTotCl scRunsTotClSafety scRunsTotClSafety_toRunsPart)
open V4b3f8f5b.Ref (scRuns_roInvAtR)
open V029ee33c.Ref (scTotCl_roInvTotAtR)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

theorem Proofs.CEqJ.holdsRuns_pool_of_holds_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {j : CEqJ T}
    (h : j.Holds (EqSem.poolR T hE hI hW1 hL)) : j.HoldsRuns (EqSemRuns.pool T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    intro γ q hq D hD hqD
    obtain ⟨h1, h2, h3⟩ := h γ q hq D hD hqD
    exact ⟨Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh)
        (fun _ _ _ => subset_rfl) h1,
      Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh) (fun _ _ _ => subset_rfl) h2,
      h3⟩
  | lab L t t' M =>
    intro γ e q hq D hD hqD
    obtain ⟨h1, h2, h3⟩ := h γ e q hq D hD hqD
    exact ⟨Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh)
        (fun _ _ _ => subset_rfl) h1,
      Machine.SafeDRev.validRuns (fun _ _ hh => monotone_namesPost _ hh) (fun _ _ _ => subset_rfl) h2,
      h3⟩

theorem Proofs.CDerOn.soundIn_ofFalse (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (𝒮.rel .tot).toSafeRel b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (𝒮.rel .tot).toSafeRel)
    (hU : R true .fixUnif → (E true).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : R false .roInv → RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (hRoT : R false .roInvTot → RoInvTotAtR (𝒮.rel .tot).toSafeRel)
    (h𝒮 : ToRunsPart 𝒮 𝓔)
    (hF : ∀ j : CEqJ T, CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j) → j.HoldsRuns (E false))
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E := by
  refine V029ee33c.Ref.CDerOn.induction_step (motive := fun j => j.SemIn 𝒮 E) (fun c b j hc hs => ?_) h
  have hd : CDerOn Sg.lift 𝓔 Ax R j := V029ee33c.Ref.CStep.toOn hc (hs.mono fun _ hj => hj.1)
  by_cases hj : ∃ je : CEqJ T, j = Vff77e904.Ref.CEqJ.judg false je
  · obtain ⟨je, rfl⟩ := hj
    have h1 := hF je hd
    cases je with
    | reg L r r' P => exact h1
    | lab L t t' M => exact h1
  · refine CDerOn.soundIn_step 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet ?_ hUN hRo hRoT h𝒮 hc
      (hs.mono fun _ hj => hj.2)
    have hj' : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l m : S.LTy} (L : LTyR T.parts Γ l)
        (t t' : CTm T Γ ξ l (.lab m)) (M : LTyR T.parts Γ m), j ≠ .eqLab false L t t' M :=
      fun L t t' M e => hj ⟨.lab L t t' M, e⟩
    intro hcu
    subst hcu
    cases hs with
    | fixUnif =>
      cases b with
      | false => exact (hj' _ _ _ _ rfl).elim
      | true => exact hU hc

theorem Proofs.CDerOn.sound_ofFalse (E : Bool → EqSemRuns T) {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (scTotCl T) b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (scTotCl T))
    (hU : R true .fixUnif → (E true).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hF : ∀ j : CEqJ T, CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j) → j.HoldsRuns (E false))
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : V933cfb5a.Ref.CJudg.Sem E j :=
  (V933cfb5a.Ref.CJudg.semIn_scRunsTotCl hE hI hW1 hL hSg).1
    (Proofs.CDerOn.soundIn_ofFalse (scRunsTotClSafety hE hI hW1 hL hSg) E hE hI hW1 hL hSg h𝓔 hnb hLaw
      hLe hDet hU hUN (fun _ => scRuns_roInvAtR hW1) (fun _ => scTotCl_roInvTotAtR hE hI hW1 hL)
      (scRunsTotClSafety_toRunsPart hE hI hW1 hL hSg) hF h)

end SSA.Vc89fc0e2.Ref
