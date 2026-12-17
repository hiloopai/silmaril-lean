module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.DetConv.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/TotBelow.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Sound

variable {R : Bool → CRule → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)

include hU hRT

theorem CDerOn.sound_std_totBelow {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (SSA.Ref.scTotBelow (thr 𝔸)).ValidReg L r P :=
  SSA.Ref.scTot_validReg_below (CDerOn.sound_std_lvl hU hRT h).1

theorem CDerOn.sound_std_totBelow_lab {Γ : Ctx sigD16} {ξ : Comp Γ} {l k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (SSA.Ref.scTotBelow (thr 𝔸)).ValidLab L t M :=
  SSA.Ref.scTot_validLab_below (CDerOn.sound_std_lvl hU hRT h).1

end Sound

end SSA.V029ee33c.SC.Std
