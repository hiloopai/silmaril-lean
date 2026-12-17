module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/TotBelow.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16 scTotBelow scTot_validReg_below scTot_validLab_below)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hU

theorem CDerOn.sound_std_totBelow {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (scTotBelow (thr 𝔸)).ValidReg L r P :=
  scTot_validReg_below (CDerOn.sound_std hU h).1

theorem CDerOn.sound_std_totBelow_lab {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (scTotBelow (thr 𝔸)).ValidLab L t M :=
  scTot_validLab_below (CDerOn.sound_std hU h).1

end Sound

end SC.Std

end SSA.Va743ddf4
