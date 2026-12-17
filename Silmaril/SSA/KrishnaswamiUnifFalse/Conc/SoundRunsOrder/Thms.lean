module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiSoundIn.SC.Conc.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifFalse.Conc.SoundRunsOrder

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Conc/SoundRunsOrder.lean`
at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`, with Claude Opus 5.5.
The one-step theorem handles both modes and both equation flags.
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Interpret one enabled rule with semantic premises. Full uniformity is
required only when this step is `fixUnif`. -/
theorem CDerOn.soundIn_step (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRule → Prop} {c : CRule} {b : Bool} {j : CJudg T 𝓔}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (𝒮.rel .tot).toSafeRel b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (𝒮.rel .tot).toSafeRel)
    (hU : c = .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : R false .roInv → RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (hRoT : R false .roInvTot → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
      {r : CTm T Γ ξ l .reg} {δ : Fx}, (𝒮.rel .tot).toSafeRel.ValidReg L r P →
      V4b3f8f5b.SC.CEffRegR L r P δ → δ.ro →
      V029ee33c.Ref.LTyR.LocksetFree L → ∀ φ : Fx, (𝒮.rel .tot).toSafeRel.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F))
    (h𝒮 : ToRunsPart 𝒮 𝓔)
    (hc : R b c) (hs : CStep Sg.lift 𝓔 Ax (fun j => j.SemIn 𝒮 E) c b j) : j.SemIn 𝒮 E :=
  Proofs.CDerOn.soundIn_step 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo hRoT h𝒮 hc hs

/-- Induct over all judgements with the original premises, including
uniformity at each flag where the rules admit `fixUnif`. -/
theorem CDerOn.soundIn (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
    {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, R b .law → SatOrderIn (E b) 𝓔 Ax (𝒮.rel .tot).toSafeRel b)
    (hLe : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, R b .det → DetSoundOrderIn (E b) (𝒮.rel .tot).toSafeRel)
    (hU : ∀ b, R b .fixUnif → (E b).Unif)
    (hUN : ∀ b, R b .fixUnifN → (E b).UnifN)
    (hRo : R false .roInv → RoInvAtR (𝒮.rel .part).toSafeRel .part)
    (hRoT : R false .roInvTot → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
      {r : CTm T Γ ξ l .reg} {δ : Fx}, (𝒮.rel .tot).toSafeRel.ValidReg L r P →
      V4b3f8f5b.SC.CEffRegR L r P δ → δ.ro →
      V029ee33c.Ref.LTyR.LocksetFree L → ∀ φ : Fx, (𝒮.rel .tot).toSafeRel.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F))
    (h𝒮 : ToRunsPart 𝒮 𝓔)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E :=
  V029ee33c.Ref.CDerOn.induction_step (motive := fun j => j.SemIn 𝒮 E)
    (fun _ b _ hc hs => CDerOn.soundIn_step 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet
      (fun e => hU b (e ▸ hc)) hUN hRo hRoT h𝒮 hc (hs.mono fun _ hj => hj.2)) h

end SSA.Vc89fc0e2.Ref
