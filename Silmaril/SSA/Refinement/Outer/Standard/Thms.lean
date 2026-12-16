module

public import Silmaril.SSA.Refinement.Outer.Der.Thms
public import Silmaril.SSA.Refinement.Guarded.Standard.Thms
public import Silmaril.SSA.Refinement.Outer.Interpreted.Thms
public import Silmaril.SSA.Refinement.Outer.Designated.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPoolThr.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-!
# Determinacy at the standard SC heap and in the scheduler

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Interpreted.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Interpreted.Ref

/-- Discharge the original determinacy obligation for all standard heap regions. -/
theorem detSound_std : (poolEq 𝔸).DetSound (effSem 𝔸) :=
  Ref.Guarded.pool_detSound equivariantD16 noInventD16 Heap.w1 localActD16
    Refinement.TypedEndpoints.standard_I0

/-- All original clauses of T2, including the thread laws and both flags
of determinacy. Only unrestricted outer uniformity is excluded. -/
theorem sound_of_no_fixUnif {R : Bool → CRuleD16 → Prop} (no : ¬ R true .fixUnif)
    {j : CEqJ (thr 𝔸)} (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg true)) :
    j.Holds (poolEq 𝔸) :=
  CEq.sound_std (fun _ => detSound_std) (fun h => (no h).elim) h

end Interpreted.SC.Std

namespace Designated.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref

/-- Discharge the original determinacy obligation for all standard heap regions. -/
theorem detSound_std : (poolEq 𝔸).DetSound (effSem 𝔸) :=
  Ref.Guarded.pool_detSound equivariantD16 noInventD16 Heap.w1 localActD16
    Refinement.TypedEndpoints.standard_I0

/-- All original clauses of T2, including the thread laws and both flags
of determinacy. Only unrestricted outer uniformity is excluded. -/
theorem sound_of_no_fixUnif {R : Bool → CRuleD16 → Prop} (no : ¬ R true .fixUnif)
    {j : CEqJ (thr 𝔸)} (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg true)) :
    j.Holds (poolEq 𝔸) :=
  CEq.sound_std (fun _ => detSound_std) (fun h => (no h).elim) h

/-- Substitute into a typed context in the released scheduler. The
context's rule set is unrestricted. See Krishnaswami’s `CEq.out_ctx_std`. -/
theorem out_ctx_of_no_fixUnif {R R' : Bool → CRuleD16 → Prop} (no : ¬ R true .fixUnif)
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
    {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEq.out_ctx_std (fun _ => detSound_std) (fun h => (no h).elim) h hC γ hp hj

end Designated.SC.Std

end SSA
