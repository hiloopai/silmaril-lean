module

public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolHoles.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (T3) at the standard model, with no hypothesis

* `CEq.ctxEq_std_inner_noEqEffect`: an equation between regions of the standard model derived with no
  law of threads and locks and without `eq-effect` is an equality by programs with holes.  It is
  `CEq.poolEqAt_std_inner_noEqEffect` (`Std/EqPoolRoCut.lean`) and then (P6) for regions
  (`Conc/EqPoolHoles.lean`).
* `prog3_ctxEq`: the equation of `Std/EqExample.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) at the standard model**, for an equation between regions derived with no law of threads
and locks and without `eq-effect`: no program with holes that is safe at the type tells the two
regions apart. -/
theorem CEq.ctxEq_std_inner_noEqEffect {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.eqReg false L r r' P)) :
    Pool.Fill.CtxEq (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std_inner_noEqEffect h
  exact PoolEqAt.ctxEq equivariant noInvent Heap.w1 localAct hv hv' hp

/-- (T3) on the equation of `Std/EqExample.lean`. -/
theorem prog3_ctxEq :
    Pool.Fill.CtxEq (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_inner_noEqEffect (prog3_eq false)

end Std

end SSA
