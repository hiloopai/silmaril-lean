module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaStoup.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaStoup.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

/-- The rules that (S4) uses at a rule `eq-effect`, for the equation between the two results: the
two rules of the stoup binding, stoup-β, the congruence of the stoup binding, `trans`, `symm`,
`refl`, `eff` and `frame` for an equation. -/
def CRule.isStoupEq : CRule → Bool
  | .sletReg | .sletLab | .stoupBetaReg | .stoupBetaLab | .congSletReg | .congSletLab | .transReg
  | .transLab | .symmReg | .symmLab | .reflLab | .effReg | .effLab | .eqFrameReg | .eqFrameLab =>
    true
  | _ => false

/-- Where the set has a rule of the total mode that has a rule of the partial mode beside it, for a
loop, `fork` or `join`, it has the rule of the partial mode. -/
def CRule.HasPart (R : Bool → CRule → Prop) : Prop :=
  (R false .fixTotal → R false .fix) ∧ (R false .forkTotal → R false .fork) ∧
    (R false .joinTotal → R false .join)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

structure StoupRules (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRule → Prop) :
    Prop where
  gen : ∀ c, c.isGen = true → R false c
  part : CRule.HasPart R
  wk : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
      {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) → ∀ A : S.Ty,
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk M.wk)
  wkG : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) →
    ∀ A : S.Ty, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG M.wk)
  frameLab : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}, CDerOn 𝒪 𝓔 Ax R (.lab μ L t M) →
    ∀ F : CAssn T Γ, CDerOn 𝒪 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  frameReg : ∀ {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ}, CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) →
    ∀ F : CAssn T Γ, CDerOn 𝒪 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  eqEff : ∀ b, R b .eqEffectReg ∨ R b .eqEffectLab → ∀ c, c.isStoupEq = true → R false c ∧ R b c

def CJudg.StoupOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) (ξ := ξ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (ξ := ξ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ ξ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F)) →
      CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.V029ee33c
