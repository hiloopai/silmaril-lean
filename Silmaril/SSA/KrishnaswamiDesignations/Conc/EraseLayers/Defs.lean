module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLayers.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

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

/-- **The erasure of `C[r]` depends on `r` through its erasure only.** -/
theorem CCtx.er_plug_congr {K : S.CTy} (C : CCtx T Γ' ξ' l' Γ ξ l K) {r r' : CTm T Γ' ξ' l' .reg}
    (h : r.er = r'.er) : (C.plug r).er = (C.plug r').er := by
  induction C <;> simp_all [CCtx.plug, CTm.er]

/-- **Equality by the contexts of the calculus**, `r ≅ r'` at the stoup `L'` from `P'`, for the
contexts typed with the rules `R`: in every such context with a hole at that type, the two have
the same `out` from each state of the precondition of the context, and neither faults. -/
def _root_.SSA.Designated.SC.CtxEqAt (Sg : Specs I.toInterpretation) (𝓔 : CEffAlg T) (Ax : CAx T)
    (R : Bool → CRuleD16 → Prop)
    (L' : LTyR T.parts Γ' l') (P' : CAssn T Γ') (r r' : CTm T Γ' ξ' l' .reg) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg}, CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P) → ∀ (γ : I.env Γ)
    {h₀ g w : W} {o : Obs}, (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ → Join h₀ g w →
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w

theorem _root_.SSA.Designated.SC.CtxEqAt.symm {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (h : CtxEqAt Sg 𝓔 Ax R L' P' r r') : CtxEqAt Sg 𝓔 Ax R L' P' r' r :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, h3⟩ := h hC γ hp hj
    exact ⟨h1.symm, h3, h2⟩

end Ref

end SSA.Designated
