module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TotCl.lean
   Revision a743ddf418004dd17b504a146be59e99a84b64d5. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Va743ddf4.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std
open SSA.Ref (CRuleD16 scTotCl scTotCl_validReg_cl scTotCl_validLab_cl)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Sound

variable {R : Bool → CRuleD16 → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
include hU

/-- Standard total region soundness followed by inclusion in hereditary validity. -/
theorem CDerOn.totCl_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .tot L r P ε)) :
    (scTotCl (thr 𝔸)).ValidReg L r P :=
  scTotCl_validReg_cl (Va743ddf4.SC.Std.CDerOn.sound_std hU h).1

/-- Standard total label soundness followed by the same inclusion. -/
theorem CDerOn.totCl_std_lab {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : Va743ddf4.Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.lab .tot L t M)) :
    (scTotCl (thr 𝔸)).ValidLab L t M :=
  scTotCl_validLab_cl (Va743ddf4.SC.Std.CDerOn.sound_std hU h).1

end Sound

end SSA.Va743ddf4.SC.Std
