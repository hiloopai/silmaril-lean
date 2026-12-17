module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EffOrder.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EffOrder.lean`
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

theorem CDerOn.proof_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  Vff77e904.Ref.CJudg.effR_of_valid not_blocked
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h)

theorem CDerOn.proof_effLabR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.lab .part L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  Vff77e904.Ref.CJudg.effLabR_of_valid not_blocked
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h)

theorem proof_effR_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((Vff77e904.SC.Std.eff 𝔸).fx ε') :=
  V4b3f8f5b.Ref.effR_forkJoin SSA.Std.equivariantD16 Heap.w1 P Q c r
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h).1
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h').1
    (CDerOn.proof_effR_std hA1 hR hR' h')

end

end SC.Std

end SSA.Va743ddf4
