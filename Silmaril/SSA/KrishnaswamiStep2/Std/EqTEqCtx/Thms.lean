module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqCtx.lean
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

variable {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **A typed context of the standard model keeps equality at a type**: its subterms without the
hole may be typed with any rules. -/
theorem teqAt_plug_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (h : TEqAt L' r r' P') {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_plug SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸)
    (fun b h => (hA1 b h).elim) h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem CEq.teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  teqAt_plug_std hA1' (CEq.teqAt_std_inner hA1 h) hC

theorem CEq.exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEq.teqAt_ctx_std_inner hA1 hA1' h hC).exits_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq.exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.exits_ctx_std_inner hA1 hA1' h hC _ hp hj

theorem CEq.out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEq.teqAt_ctx_std_inner hA1 hA1' h hC).out_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq.out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  (CEq.out_ctx_std_inner hA1 hA1' h hC _ hp hj).1

/-- The equation of `SC/Std/EqExample.lean` in the context `let k' = k; −`: the two programs have
the same outcomes of the runs that exit, and neither faults. -/
theorem prog3_exits_ctx_seg {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (model 𝔸).env []))))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.exits_closed_ctx_std_inner (R' := fun _ => Ref.CRule.NoEqEffectA1) (fun _ h => h.1.2 rfl)
    (fun _ h => h.2 rfl) (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

/-- The equation of `SC/Std/EqExample.lean` in the context `let k' = k; −`: the two programs have
the same `out`. -/
theorem prog3_out_ctx_seg {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.out_closed_ctx_std_inner (R' := fun _ => Ref.CRule.NoEqEffectA1) (fun _ h => h.1.2 rfl)
    (fun _ h => h.2 rfl) (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

theorem CEq.out_ctx_std_of_thr_seg {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸))
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEq.proof_out_ctx_std_of_thr_seg hA1 hA1' hDet hU hThr h hC γ hp hj

end SC.Std

end SSA.Vff77e904
