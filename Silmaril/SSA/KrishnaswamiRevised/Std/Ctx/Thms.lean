module

public import Silmaril.SSA.Krishnaswami.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Ctx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The rules of equality are not the rules `eq-effect`. -/
theorem noEqEffect_of_isEqRev : ∀ c : CRuleRev, c.isEq = true → CRuleRev.NoEqEffect c := by
  intro c hc
  cases c <;> first | exact absurd hc (by decide) | decide

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **Congruence at the standard model**: an equation derived without `eq-effect`, in a context
typed without `eq-effect`, is derived without `eq-effect`; and with no law of threads if the
equation has none. -/
theorem CEqRev.cong_std {b : Bool}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoEqEffect (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' l'}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoEqEffect L' P' J) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoEqEffect ((J.eq r r').judgRev b) :=
  CCtxDerRev.cong (fun _ hc => hc) noEqEffect_of_isEqRev ⟨by decide, by decide⟩
    (CLawRev.substClosed ax_substClosed) h hC

/-- **Contextual equivalence at the standard model**, for an equation between regions derived
with no law of threads and locks and without `eq-effect`, `det` and `fix-unif`: in every context
of the calculus typed without `eq-effect`, the two regions have the same `out` from each state of
the precondition of the context, and it is not a fault. -/
theorem CEqRev.out_ctx_std_inner_noEqEffect
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoEqEffect L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  obtain ⟨hv, hv', he⟩ := CEqRev.poolEqAt_std_inner_noEqEffect h
  exact CCtxDerRev.out_eq_of_poolEqAt equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun h => h.1 rfl) (fun h => h.2 rfl) hv hv' he hC γ hp hj

/-- The same for a closed program: the context has no free variable. -/
theorem CEqRev.out_closed_ctx_std_inner_noEqEffect
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDerRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoEqEffect L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  (CEqRev.out_ctx_std_inner_noEqEffect h hC _ hp hj).1

end Std

end SSA
