module

public import Silmaril.SSA.KrishnaswamiUnifFalse.Conc.SoundUnifFalse.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiUnifFalse.Std.SoundUnifFalse

/-!
[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/SC/Std/SoundUnifFalse.lean`
at `c89fc0e23c4af994033f7f6d3bb2d546cc6bde33`, with Claude Opus 5.5.
Discharge the false equations using equality at a type in the standard model.
-/

public section

namespace SSA.Vc89fc0e2.SC.Std

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg
open V029ee33c.Ref (CRule CDerOn)
open Vff77e904.SC.Std (eff eff_actValid)
open V933cfb5a.SC.Std (satOrderIn_totCl_std detSoundOrderIn_totCl_std)
open Designated.SC.Std (thr specs ax poolEqRuns teqEq specs_valid not_blocked unif_teqEq)
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Use a pure simulation, threadwise label typings and commutation at
thread equality. The fixpoints agree on pool runs without a name-retention premise. -/
theorem CEqLab.fixUnif_teq_runs {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
    {M : LTyR (thr 𝔸).parts Γ m} {M' : LTyR (thr 𝔸).parts Γ m'}
    {s : CTm (thr 𝔸) Γ ξ l (.lab k)} {h : CTm (thr 𝔸) Γ ξ m' (.lab m)}
    {t : CTm (thr 𝔸) Γ ξ (.prod k m) (.lab m)} {t' : CTm (thr 𝔸) Γ ξ (.prod k m') (.lab m')}
    (hp : h.Pure) (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (teqEq 𝔸) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns (poolEqRuns 𝔸) L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.CEqLab.fixUnif_teq_runs hp hs ht ht' hh he

variable {R : Bool → CRule → Prop} (hU : R true .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- Interpret all judgements given soundness of the derivable false equations.
The standard model supplies the remaining laws except uniformity at true. -/
theorem CDerOn.sound_std_ofFalse
    (hF : ∀ j : CEqJ (thr 𝔸), CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg false j) →
      j.HoldsRuns (poolEqRuns 𝔸))
    {j : Vff77e904.Ref.CJudg (thr 𝔸) (eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) : V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  Proofs.CDerOn.sound_std_ofFalse hU hF h

end SSA.Vc89fc0e2.SC.Std
