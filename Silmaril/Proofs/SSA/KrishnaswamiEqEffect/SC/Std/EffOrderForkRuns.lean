module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.SoundRunsOrderLaws.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Std.EffOrderForkRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EffOrderForkRuns.lean`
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

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem proof_effR_forkJoin_of_der_runs {R : Bool → CRuleD16 → Prop}
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R
      (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : Ref.CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((Vff77e904.SC.Std.eff 𝔸).fx ε') :=
  V4b3f8f5b.Ref.effR_forkJoin_runs SSA.Std.equivariantD16 Heap.w1 P Q c r
    (CDerOn.reg_std_ofDet hDet hU h).1
    (CDerOn.reg_std_ofDet hDet hU h').1
    (CDerOn.reg_std_ofDet hDet hU h').2

end

end SC.Std

end SSA.Va743ddf4
