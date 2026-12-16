module

public import Silmaril.SSA.Krishnaswami.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolHoles.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolHoles.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) at the standard model**, for an equation between regions derived with no law of threads
and locks and without `eq-effect`, `det` and `fix-unif`: no program with holes that is safe at the
type tells the two regions apart. -/
theorem CEqRev.ctxEq_std_inner_noEqEffect {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEqRev.poolEqAt_std_inner_noEqEffect h
  exact PoolEqAt.ctxEqRev equivariant noInvent Heap.w1 localAct hv hv' hp

/-- (T3) on the equation of `Std/EqExample.lean`. -/
theorem prog3_ctxEqRev :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEqRev.ctxEq_std_inner_noEqEffect (prog3_eqRev false)

end Std

end SSA
