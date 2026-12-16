module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S2) for a label term whose type is beside a frame. -/
theorem CDerRev.wk_lab_star {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} {F : CAssn T Γ}
    (hlaw : CLawRev.SubstClosed 𝓔 Ax) (h : CDerRev Sg 𝓔 Ax (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerRev Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) := by
  have h' := h.wk_lab hlaw A
  rwa [LTyR.wk_star] at h'

/-- What (S4) says of a typing judgement with the stoup `M`: a label term of the type `M ∗ F`, in a
mode below, can be put for the stoup, and the result has the type beside `F`.  The induction asks
nothing of an equation: at `eq-effect` the equation between the two results is derived from the
equation of the premise, by stoup-β and the congruence of the stoup binding. -/
def CJudgRev.StoupOK (Sg : Specs I) (Ax : CAx T) : CJudgRev T 𝓔 → Prop
  | .reg (Γ := Γ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F)) → CDerRev Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerRev Sg 𝓔 Ax (.lab μ' L t (M.star F)) → CDerRev Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
