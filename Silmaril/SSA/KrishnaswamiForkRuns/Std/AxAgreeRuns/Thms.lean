module

public import Silmaril.SSA.KrishnaswamiForkRuns.Std.AxAgreeRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/AxAgreeRuns.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std _root_.SSA.V4b3f8f5b.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

/-- **Each axiom of the standard model, with its two sides valid on runs**: the heap equations and
the axioms of `flip` hold of the equality of pools on runs. -/
theorem poolEqAtRuns_ax {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P) (hv : (scRuns (thr 𝔸)).ValidReg L s P)
    (hv' : (scRuns (thr 𝔸)).ValidReg L s' P) : PoolEqAtRuns s s' P :=
  (agreeAtRuns_ax h).poolEqAtRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked hv hv'

/-- **`flip-swap` with a variable, with its two sides valid on runs.** -/
theorem poolEqAtRuns_flipNot {L : LTyR (thr 𝔸).parts Γ k}
    (r : CTm (thr 𝔸) (.sum .unit .unit :: Γ) ξ.c k .reg) {P : CAssn (thr 𝔸) Γ}
    (hv : (scRuns (thr 𝔸)).ValidReg L (.op SSA.Std.SEOpD16.flip .unit r) P)
    (hv' : (scRuns (thr 𝔸)).ValidReg L (.op SSA.Std.SEOpD16.flip .unit (flipSwap r)) P) :
    PoolEqAtRuns (.op SSA.Std.SEOpD16.flip .unit r) (.op SSA.Std.SEOpD16.flip .unit (flipSwap r)) P :=
  (agreeAtRuns_flipNot r P).poolEqAtRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked hv hv'

variable (𝔸) in
/-- **The axioms of the standard model, `observe` and `observe-discard`, at the equality of pools on
runs**: the goals `PoolInnerLawsRuns` are theorems at the standard model. -/
theorem poolInnerLawsRuns_std : PoolInnerLawsRuns (thr 𝔸) (ax 𝔸) :=
  poolInnerLawsRuns_ofAx SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked agreeAtRuns_ax

end SSA.V4b3f8f5b.SC.Std

namespace SSA.SC.Std
export _root_.SSA.V4b3f8f5b.SC.Std (poolEqAtRuns_ax poolEqAtRuns_flipNot poolInnerLawsRuns_std)
end SSA.SC.Std
