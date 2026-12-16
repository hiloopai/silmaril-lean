module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) for `out⁺` at the standard model**, for an equation between regions derived with no law of
threads and locks, with any rules. -/
theorem CEq.ctxEqR_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtR_std_inner h
  exact PoolEqAtR.ctxEqR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 hv hv' hp

/-- (T3) for `out⁺` on the equation of `SC/Std/EqExample.lean`. -/
theorem prog3_ctxEqR :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEqR_std_inner (_root_.SSA.Lockset.SC.Std.prog3_eq false)

end SC.Std

end SSA.Designated
