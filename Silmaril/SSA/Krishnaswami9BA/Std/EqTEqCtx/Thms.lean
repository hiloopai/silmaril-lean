module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEqCtx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Ctx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqCtx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqCtx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
  {r r' : CTm9BA (thrD16 𝔸) Γ' ξ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}

/-- **A typed context of the standard model keeps equality at a type**: its subterms without the
hole may be typed with any rules. -/
theorem teqAt_plug_std9BA {R : Bool → CRuleD16 → Prop} (h : TEqAt9BA L' r r' P') {Γ : Ctx sigD16} {ξ : Comp Γ}
    {l : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  CCtxDer9BA.teqAt_plug equivariantD16 noInventD16 Heap.w1 localActD16
    specs_validD16 (fun h hv hv' => teqAt_ax9BA h hv hv') h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem CEq9BA.teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P)) :
    TEqAt9BA L (C.plug r) (C.plug r') P :=
  teqAt_plug_std9BA (CEq9BA.teqAt_std_inner h) hC

/-- **Contextual equivalence for the exits at the standard model**, for an equation between
regions derived with no law of threads and locks, with any rules, `eq-effect` too: in every context
of the calculus, typed with any rules, from each state of the precondition of the context, the
scheduler has the same outcomes of the runs that exit on the two programs, and no run of either
faults. -/
theorem CEq9BA.exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEq9BA.teqAt_ctx_std_inner h hC).exits_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq9BA.exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts [] l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssnD16 (thrD16 𝔸) []}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w x ↔
        (modelD16 𝔸).Mt.withSched.ExitsTo
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w x) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  CEq9BA.exits_ctx_std_inner h hC _ hp hj

/-- **Contextual equivalence at the standard model, (G6)**, for an equation between regions
derived with no law of threads and locks, with any rules, `eq-effect`, `det` and `fix-unif` too: in
every context of the calculus, typed with any rules, from each state of the precondition of the
context, the scheduler has the same `out` on the two programs, divergence included, and it is not
a fault. -/
theorem CEq9BA.out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEq9BA.teqAt_ctx_std_inner h hC).out_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq9BA.out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts [] l} {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssnD16 (thrD16 𝔸) []}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (modelD16 𝔸).env []))))) w =
      (modelD16 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  (CEq9BA.out_ctx_std_inner h hC _ hp hj).1

/-- The equation of `Std/EqExample.lean` in the context `let k' = k; −`: the two programs have the
same outcomes of the runs that exit, and neither faults. -/
theorem prog3_exits_ctx9BA {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅).sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (∀ x, (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm9BA.slet .stoup (prog39BA (𝔸 := 𝔸))).den (PUnit.unit : (modelD16 𝔸).env []))))) w x ↔
        (modelD16 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget
          ((CTm9BA.slet .stoup (exit79BA (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (modelD16 𝔸).env []))))) w x) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm9BA.slet .stoup (prog39BA (𝔸 := 𝔸))).den (PUnit.unit : (modelD16 𝔸).env []))))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget
          ((CTm9BA.slet .stoup (exit79BA (𝔸 := 𝔸) (Γ := []))).den
            (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  CEq9BA.exits_closed_ctx_std_inner (R' := fun _ => CRuleD16.NoEqEffect) (prog3_eq9BA false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

/-- The equation of `Std/EqExample.lean` in the context `let k' = k; −`: the two programs have the
same `out`. -/
theorem prog3_out_ctx9BA {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈
      (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅).sat (PUnit.unit : (modelD16 𝔸).env [])) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm9BA.slet .stoup (prog39BA (𝔸 := 𝔸))).den (PUnit.unit : (modelD16 𝔸).env []))))) w =
      (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm9BA.slet .stoup (exit79BA (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (modelD16 𝔸).env []))))) w :=
  CEq9BA.out_closed_ctx_std_inner (R' := fun _ => CRuleD16.NoEqEffect) (prog3_eq9BA false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

/-- **Contextual equivalence at the standard model, from the laws of threads and locks for
pools**: an equation between regions derived with the rules `R`, the laws of threads and locks
and the rules `eq-effect` too, in a context typed with any rules, gives the same `out` of the two
programs, and it is not a fault.  If `R true` has the rule `det`, or `fix-unif`, the equality of
pools is to have what the rule asks. -/
theorem CEq9BA.out_ctx_std_of_thr {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸))
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer9BA.out_eq_of_eq_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') (fun _ => sat_poolEq_of_thr9BA hThr) hDet hU h hC γ hp hj

end Std

end SSA
