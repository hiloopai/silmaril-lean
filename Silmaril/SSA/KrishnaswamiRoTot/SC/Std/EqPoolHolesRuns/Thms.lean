module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.TotCl.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqPoolHolesRuns.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63` and
`8d3c3398f1c98f48710238068c37b3059f4703a8`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRule → Prop}
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)

section

include hLaw hDet hU hRT

theorem CEq.ctxEq_std_ofLaws {b : Bool} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (CEq.sound_std_ofLaws hLaw hDet hU hRT (j := .reg L r r' P) h)

theorem prog3_ctxEq_ofLaws (hR : ∀ b c, CRule.NoDet c → R b c) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofLaws hLaw hDet hU hRT
    ((prog3_eq false).mono fun b c h => hR b c ⟨h.1.1, h.2⟩)

end

omit hLaw in
theorem CEq.ctxEq_std_ofDet (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)
    {b : Bool} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_ofLaws (fun b _ => Vff77e904.SC.Std.satOrder_std_laws b) hDet hU hRT h

theorem CEq.ctxEq_std (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (CEq.sound_std hU (j := .reg L r r' P) h)

theorem prog3_ctxEq :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofDet (R := fun _ => CRule.NoDetRo) (fun _ h => absurd rfl h.1.2.1)
    (fun _ h => absurd rfl h.1.2.2) (fun h => absurd rfl h.2.2)
    ((prog3_eq_noRo false).mono fun _ _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)

end SSA.V029ee33c.SC.Std

namespace SSA.V8d3c3398.SC.Std

/-! The level-reading statements retain their hypotheses under explicit names. -/

alias CEq.ctxEq_std_ofDet_lvl := SSA.V029ee33c.SC.Std.CEq.ctxEq_std_ofDet

alias CEq.ctxEq_std_ofLaws_lvl := SSA.V029ee33c.SC.Std.CEq.ctxEq_std_ofLaws

alias prog3_ctxEq_ofLaws_lvl := SSA.V029ee33c.SC.Std.prog3_ctxEq_ofLaws

end SSA.V8d3c3398.SC.Std
