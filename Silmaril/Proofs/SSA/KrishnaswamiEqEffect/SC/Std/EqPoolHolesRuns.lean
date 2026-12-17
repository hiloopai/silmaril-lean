module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesRuns.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolHolesRuns.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

section

include hLaw hDet hU

theorem CEq.proof_ctxEq_std_ofLaws {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (SSA.Std.modelD16 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    (CEq.sound_std_ofLaws hLaw hDet hU (j := .reg L r r' P) h)

end

omit hLaw in
theorem CEq.proof_ctxEq_std_ofDet (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (SSA.Std.modelD16 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.proof_ctxEq_std_ofLaws (fun b _ => satOrder_std_laws b) hDet hU h

theorem proof_prog3_ctxEq :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (SSA.Std.modelD16 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.proof_ctxEq_std_ofDet (R := fun _ => CRuleD16.NoDetRo) (fun _ h => absurd rfl h.1.2.1)
    (fun _ h => absurd rfl h.1.2.2)
    ((prog3_eq_noRo false).mono fun _ _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩)

end SC.Std

end SSA.Va743ddf4
