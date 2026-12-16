module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEqEff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqCtx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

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

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **A typed context of the standard model keeps equality at a type**: its subterms without the
hole may be typed with any rules. -/
theorem teqAt_plug_std {R : Bool → CRuleD16 → Prop} (h : TEqAt L' r r' P') {Γ : Ctx sigD16} {ξ : Comp Γ}
    {l : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_plug equivariantD16 noInventD16 Heap.w1 localActD16
    specs_valid (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸) h hC

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules, in a context typed with any rules: `C[r]` and `C[r']` are equal at the type, at each
part of the precondition of the context. -/
theorem CEq.teqAt_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  teqAt_plug_std (CEq.teqAt_std_inner h) hC

/-- **Contextual equivalence for the exits at the standard model**, for an equation between
regions derived with no law of threads and locks, with any rules, `eq-effect` too: in every context
of the calculus, typed with any rules, from each state of the precondition of the context, the
scheduler has the same outcomes of the runs that exit on the two programs, and no run of either
faults. -/
theorem CEq.exits_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        (model 𝔸).Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CEq.teqAt_ctx_std_inner h hC).exits_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq.exits_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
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
  CEq.exits_ctx_std_inner h hC _ hp hj

/-- **Contextual equivalence at the standard model, (G6)**, for an equation between regions
derived with no law of threads and locks, with any rules, `eq-effect`, `det` and `fix-unif` too: in
every context of the calculus, typed with any rules, from each state of the precondition of the
context, the scheduler has the same `out` on the two programs, divergence included, and it is not
a fault. -/
theorem CEq.out_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CEq.teqAt_ctx_std_inner h hC).out_eq equivariantD16 noInventD16 Heap.w1 localActD16 γ hp hj

/-- The same for a closed program: the context has no free variable, and the precondition has the
token `obs(⊤, ∅)`. -/
theorem CEq.out_closed_ctx_std_inner {R R' : Bool → CRuleD16 → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' ξ' l' [] .nil l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out
        (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  (CEq.out_ctx_std_inner h hC _ hp hj).1

/-- The equation of `SC/Std/EqExample.lean` in the context `let k' = k; −`: the two programs have
the same outcomes of the runs that exit, and neither faults. -/
theorem prog3_exits_ctx {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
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
  CEq.exits_closed_ctx_std_inner (R' := fun _ => CRuleD16.NoEqEffect) (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

/-- The equation of `SC/Std/EqExample.lean` in the context `let k' = k; −`: the two programs have
the same `out`. -/
theorem prog3_out_ctx {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Ref.obsA (thr 𝔸) [] ⊤ ∅).sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (prog3 (𝔸 := 𝔸))).den (PUnit.unit : (model 𝔸).env []))))) w =
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget
        ((CTm.slet .stoup (exit7 (𝔸 := 𝔸) (Γ := []))).den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.out_closed_ctx_std_inner (R' := fun _ => CRuleD16.NoEqEffect) (prog3_eq false)
    (C := .sletR .stoup .hole) (.sletRegR (.stoup (by decide) .part) .hole) hp hj

/-- **Contextual equivalence at the standard model, from the laws of threads and locks for
pools**: an equation between regions derived with the rules `R`, the laws of threads and locks
and the rules `eq-effect` too, in a context typed with any rules, gives the same `out` of the two
programs, and it is not a fault.  If `R true` has the rule `det`, or `fix-unif`, the equality of
pools is to have what the rule asks. -/
theorem CEq.out_ctx_std_of_thr {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸))
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.out_eq_of_eq_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (fun h hv hv' => teqAt_ax h hv hv') (eff_actValid 𝔸)
      (fun _ => sat_poolEq_of_thr hThr) hDet hU h hC γ hp hj

end SC.Std

end SSA.Designated
