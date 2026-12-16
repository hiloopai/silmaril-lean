module

public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

/-- **Equality by the contexts of the calculus**, `r ≅ r'` at the stoup `L'` from `P'`, for the
contexts typed with the rules `R`: in every such context with a hole at that type, the two have
the same `out` from each state of the precondition of the context, and neither faults. -/
def Graded.CtxEqAt (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop)
    (L' : LTyRD16 T.parts Γ' l') (P' : CAssnD16 T Γ') (r r' : CTm9BA T Γ' ξ' l' .reg) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}, Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → ∀ (γ : I.env Γ)
    {h₀ g w : W} {o : Obs}, (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ → Join h₀ g w →
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w

end Ref

end SSA
