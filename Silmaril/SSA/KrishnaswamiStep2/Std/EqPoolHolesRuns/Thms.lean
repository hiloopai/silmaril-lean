module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrderLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

section

include hLaw hDet hU hRoT

theorem CEq.ctxEq_std_ofLaws {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    (CEq.sound_std_ofLaws hLaw hDet hU hRoT (j := .reg L r r' P) h)

/-- (T3) for `out⁺`, on runs, on the equation of `SC/Std/EqExample.lean`, for rules that have those
of `CRule.NoDet`, with which it is derived. -/
theorem prog3_ctxEq_ofLaws (hR : ∀ b c, CRuleD16.NoDet c → R b c) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofLaws hLaw hDet hU hRoT ((prog3_eq false).mono fun b c h => hR b c ⟨h.1.1, h.2⟩)

end

omit hLaw in
/-- **(T3) for `out⁺` at the standard model, from the one soundness on runs, with the laws
proved.**  `CEq.ctxEq_std_ofLaws` with no hypothesis on the laws. -/
theorem CEq.ctxEq_std_ofDet (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, R b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU hRoT h

theorem prog3_ctxEq :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_ofDet (R := fun _ => CRuleD16.NoDetRo) (fun _ h => absurd rfl h.1.2.1)
    (fun _ h => absurd rfl h.1.2.2) (fun _ h => absurd rfl h.2)
    ((prog3_eq_noRo false).mono fun _ _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)

end SC.Std

end SSA.Vff77e904
