module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEqCtx.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.EqTEqCtx

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqTEqCtx.lean`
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

variable {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem teqAt_plug_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : TEqAt L' r r' P') {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  proof_teqAt_plug_std hA1 hEE h hC

/-- Plug a false-flag equation into a typed context. Each rule set has its own restrictions. -/
theorem CEq.teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CEq.proof_teqAt_ctx_std_inner hA1 hEE hA1' hEE' h hC

theorem CEq.exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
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
  CEq.proof_exits_ctx_std_inner hA1 hEE hA1' hEE' h hC γ hp hj

theorem CEq.exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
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
  CEq.proof_exits_closed_ctx_std_inner hA1 hEE hA1' hEE' h hC hp hj

theorem CEq.out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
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
  CEq.proof_out_ctx_std_inner hA1 hEE hA1' hEE' h hC γ hp hj

theorem CEq.out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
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
  CEq.proof_out_closed_ctx_std_inner hA1 hEE hA1' hEE' h hC hp hj

theorem prog3_exits_ctx_seg {h₀ g w : Heap 𝔸}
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
  proof_prog3_exits_ctx_seg hp hj

theorem prog3_out_ctx_seg {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (SSA.Std.modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w =
      (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (SSA.Std.modelD16 𝔸).env []))))) w :=
  proof_prog3_out_ctx_seg hp hj

theorem CEq.out_ctx_std_of_thr_seg {R R' : Bool → CRuleD16 → Prop}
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
  CEq.proof_out_ctx_std_of_thr_seg hA1 hEE hA1' hEE' hDet hU hThr h hC γ hp hj

end SC.Std

end SSA.Va743ddf4
