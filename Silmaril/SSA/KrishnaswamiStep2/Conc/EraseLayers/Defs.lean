module

public import Silmaril.SSA.Krishnaswami599.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

/-- **Equality by the contexts of the calculus**, `r ≅ r'` at the stoup `L'` from `P'`, for the
contexts typed with the rules `R`: in every such context with a hole at that type, the two have
the same `out` from each state of the precondition of the context, and neither faults. -/
def _root_.SSA.Vff77e904.SC.CtxEqAt (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → CRuleD16 → Prop)
    (L' : LTyR T.parts Γ' l') (P' : CAssn T Γ') (r r' : CTm T Γ' ξ' l' .reg) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg}, CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P) → ∀ (γ : I.env Γ)
    {h₀ g w : W} {o : Obs}, (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ → Join h₀ g w →
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w

end Ref

end SSA.Vff77e904
