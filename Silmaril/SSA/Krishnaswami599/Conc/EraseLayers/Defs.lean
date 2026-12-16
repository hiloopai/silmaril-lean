module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLayers.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# The two layers: a refined equation, and its erasure
(notes/concurrent/equations.md 4.15, (R1) and (R2); theorems.md (T3), (S12); plan decision 53)

* `CCtx.er_plug_congr`: **the erasure of `C[r]` depends on `r` through its erasure only.**
* `CCtxDer.out_er_eq_of_eq_inner`: **(R2), down.**  If `r = r'` is derived with no law of threads,
  the erasures of `C[r]` and of `C[r']` have the same `out` in every typed context `C`, from each
  state of its precondition, and neither faults.  It is (T3) and then erasure for pools, twice.
  `CCtxDer.out_er_eq_of_eq_thr`: the same for an equation with the laws of threads, under the
  hypotheses of (T2) for them.
* `CCtxDer.out_eq_of_er_eq`: **(R1), for one erasure.**  Two valid regions with the same erasure
  have the same `out` in every context typed without the rules `eq-effect`.  They need not be
  equal as pools: they may differ in the formulas of a `fork` or of a `newlock`.
  `CCtxDer.out_eq_of_er_eq_any`: the same for a context typed with any rules, if the two sides of
  each axiom are equal at the type when they are valid.
* `CtxEqAt`: **equality by the contexts of the calculus**, `r ≅ r'`.  It is symmetric and
  transitive (`CtxEqAt.symm`, `CtxEqAt.trans`).  It has the two sides of a derivable equation
  (`CDerOn.ctxEqAt_inner`, `CDerOn.ctxEqAt_thr`; this is (T3)) and two valid regions with the same
  erasure (`CtxEqAt.of_er_eq`).  Two regions related by it have erasures with the same `out` in
  every typed context (`CtxEqAt.out_er`).

Not here: (R1) for two erasures related by the equality of erased terms, which asks that this
equality is sound for the `out` of erased programs.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

/-- **Equality by the contexts of the calculus**, `r ≅ r'` at the stoup `L'` from `P'`, for the
contexts typed with the rules `R`: in every such context with a hole at that type, the two have
the same `out` from each state of the precondition of the context, and neither faults. -/
def CtxEqAt (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop)
    (L' : LTyRD16 T.parts Γ' l') (P' : CAssnD16 T Γ') (r r' : CTm9BA T Γ' ξ' l' .reg) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}, CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P) → ∀ (γ : I.env Γ)
    {h₀ g w : W} {o : Obs}, (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ → Join h₀ g w →
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w

end Ref

end SSA
