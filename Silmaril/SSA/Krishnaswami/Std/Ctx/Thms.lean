module

public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Ctx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Contextual equivalence at the standard model, with no hypothesis

* `CEq.out_ctx_std_inner_noEqEffect`: an equation between regions of the standard model derived with
  no law of threads and locks and without `eq-effect` gives the same `out` of `C[r]` and `C[r']`, for
  every context `C` of the calculus that is typed without `eq-effect`, from every state of the
  precondition of the context; and it is not a fault.  It is `CEq.poolEqAt_std_inner_noEqEffect`
  (`Std/EqPoolRoCut.lean`) and then (P6) for the contexts of the calculus (`Conc/CtxSound.lean`).
* `CEq.out_closed_ctx_std_inner_noEqEffect`: the same for a closed program `C[r]`.
* `CEq.cong_std`: the equation between `C[r]` and `C[r']` is derived, with no law of threads and
  without `eq-effect`.
* `prog3_out_ctx`: the equation of `Std/EqExample.lean`, in the context `let k' = k; −`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The rules of equality are not the rules `eq-effect`. -/
theorem noEqEffect_of_isEq : ∀ c : CRule, c.isEq = true → CRule.NoEqEffect c := by
  intro c hc
  cases c <;> first | exact absurd hc (by decide) | decide

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **Congruence at the standard model**: an equation derived without `eq-effect`, in a context
typed without `eq-effect`, is derived without `eq-effect`; and with no law of threads if the
equation has none. -/
theorem CEq.cong_std {b : Bool}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' l'}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect L' P' J) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect ((J.eq r r').judg b) :=
  CCtxDer.cong (fun _ hc => hc) noEqEffect_of_isEq ⟨by decide, by decide⟩
    (CLaw.substClosed ax_substClosed) h hC

/-- **Contextual equivalence at the standard model**, for an equation between regions derived
with no law of threads and locks and without `eq-effect`: in every context of the calculus typed
without `eq-effect`, the two regions have the same `out` from each state of the precondition of the
context, and it is not a fault. -/
theorem CEq.out_ctx_std_inner_noEqEffect
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  obtain ⟨hv, hv', he⟩ := CEq.poolEqAt_std_inner_noEqEffect h
  exact CCtxDer.out_eq_of_poolEqAt equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun h => h.1 rfl) (fun h => h.2 rfl) hv hv' he hC γ hp hj

/-- The same for a closed program: the context has no free variable. -/
theorem CEq.out_closed_ctx_std_inner_noEqEffect
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  (CEq.out_ctx_std_inner_noEqEffect h hC _ hp hj).1

/-- The equation of `Std/EqExample.lean` in the context `let k' = k; −`: the two programs have the
same `out`. -/
theorem prog3_out_ctx {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.out_closed_ctx_std_inner_noEqEffect (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

end Std

end SSA
