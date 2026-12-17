module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEqCtx.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqTEqCtx.lean`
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

variable {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem proof_teqAt_plug_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : TEqAt L' r r' P') {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_plug SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸)
    (fun b h => (hA1 b h).elim) hEE h hC

theorem CEq.proof_teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  proof_teqAt_plug_std hA1' hEE' (CEq.teqAt_std_inner (hEE := hEE) hA1 h) hC

theorem CEq.proof_exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEq.proof_teqAt_ctx_std_inner (hEE := hEE) hA1 hA1' hEE' h hC).exits_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 γ hp hj

theorem CEq.proof_exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SSA.Std.modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w x ↔
        (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w x) ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w :=
  CEq.proof_exits_ctx_std_inner (hEE := hEE) hA1 hA1' hEE' h hC _ hp hj

theorem CEq.proof_out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEq.proof_teqAt_ctx_std_inner (hEE := hEE) hA1 hA1' hEE' h hC).out_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 γ hp hj

theorem CEq.proof_out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SSA.Std.modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (SSA.Std.modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w =
      (SSA.Std.modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w :=
  (CEq.proof_out_ctx_std_inner (hEE := hEE) hA1 hA1' hEE' h hC _ hp hj).1

theorem proof_prog3_exits_ctx_seg {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (SSA.Std.modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w x ↔
        (SSA.Std.modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w x) ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w :=
  CEq.proof_exits_closed_ctx_std_inner (R' := fun _ => Ref.CRuleD16.NoEqEffectA1) (fun _ h => h.1.2 rfl)
    ⟨by decide, by decide⟩ (fun _ h => h.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

theorem proof_prog3_out_ctx_seg {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (SSA.Std.modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w =
      (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w :=
  CEq.proof_out_closed_ctx_std_inner (R' := fun _ => Ref.CRuleD16.NoEqEffectA1) (fun _ h => h.1.2 rfl)
    ⟨by decide, by decide⟩ (fun _ h => h.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

theorem CEq.proof_out_ctx_std_of_thr_seg {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (Vff77e904.SC.Std.eff 𝔸))
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.out_eq_of_eq_thr SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid
    (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hEE (fun b h => (hA1' b h).elim) hEE'
      (fun _ => sat_poolEq_of_thr hThr) hDet hU h hC γ hp hj

end SC.Std

end SSA.Va743ddf4
