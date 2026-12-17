module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesR.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolHolesR.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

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

theorem CEq.ctxEqR_std_inner_seg {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqR (SSA.Std.modelD16 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std_inner (hEE := hEE) hA1 h
  exact Designated.SC.PoolEqAtR.ctxEqR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 hv hv' hp

theorem prog3_ctxEqR_seg :
    SSA.Pool.Fill.CtxEqR (SSA.Std.modelD16 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEqR_std_inner_seg (fun _ h => h.1.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)

end SC.Std

end SSA.Va743ddf4
