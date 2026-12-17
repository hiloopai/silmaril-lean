module

public import Silmaril.SSA.KrishnaswamiUnifFalse.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifFalse.Conc.SoundUnifFalse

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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Keep the pool comparison on runs and weaken both endpoints
from threadwise safety to validity on runs. -/
theorem CEqJ.holdsRuns_pool_of_holds_pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {j : CEqJ T}
    (h : j.Holds (EqSem.poolR T hE hI hW1 hL)) : j.HoldsRuns (EqSemRuns.pool T hE hI hW1 hL) :=
  Proofs.CEqJ.holdsRuns_pool_of_holds_pool hE hI hW1 hL h

/-- Use `hF` on derivable false equations and the one-step theorem elsewhere.
The rule set may use `fixUnif` at false even without uniformity of `E false`. -/
theorem CDerOn.soundIn_ofFalse (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSemRuns T)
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
    (hRoT : R false .roInvTot → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ}
      {r : CTm T Γ ξ l .reg} {δ : Fx}, (𝒮.rel .tot).toSafeRel.ValidReg L r P →
      V4b3f8f5b.SC.CEffRegR L r P δ → δ.ro →
      V029ee33c.Ref.LTyR.LocksetFree L → ∀ φ : Fx, (𝒮.rel .tot).toSafeRel.ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F))
    (h𝒮 : ToRunsPart 𝒮 𝓔)
    (hF : ∀ j : CEqJ T, CDerOn Sg.lift 𝓔 Ax R (Vff77e904.Ref.CEqJ.judg false j) → j.HoldsRuns (E false))
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) : j.SemIn 𝒮 E :=
  Proofs.CDerOn.soundIn_ofFalse 𝒮 E hE hI hW1 hL hSg h𝓔 hnb hLaw hLe hDet hU hUN hRo hRoT h𝒮 hF h

end SSA.Vc89fc0e2.Ref
