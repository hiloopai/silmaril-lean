module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.SoundRunsOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/DetOrder.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CDerOn.sound_std_ofLaws_ofConv_lvl {R : Bool → CRule → Prop}
    (hC : V4b3f8f5b.SC.Pool.DetConv (model 𝔸).Mt (thr 𝔸).sem)
    (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    TotalMode.Ref.CJudg.SemLvl (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.sound_std_ofLaws_lvl hLaw (fun _ _ => V4b3f8f5b.SC.Std.detSoundOrder_std hC) hU hRT h

end SSA.V029ee33c.SC.Std
