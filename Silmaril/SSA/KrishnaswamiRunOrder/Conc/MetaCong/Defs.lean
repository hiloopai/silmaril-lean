module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Embed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {Sg : OpSpecs T} {Ax : CAx T}

/-- **The equation follows the typing**, for a relation on terms and a mode `ν`.  For a typing of
`r` at `P` in a mode that `ν` is below, and `Rel r r'`: the equation `r = r' : P`, and a typing
of `r'` at `P`, in the mode `ν`, with the same rules, at an effect with every predicate of that of
`r`.  For a label term, at the same type. -/
def CJudg.Follows (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel T) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ _ r r' → CDer Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, CDerOn Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ _ t t' → CDer Sg 𝓔 Ax (.eqLab b L t t' M) ∧
      CDerOn Sg 𝓔 Ax R (.lab ν L t' M)
  | _ => True

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `refl`, from a typing in any mode. -/
theorem CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) : CDer Sg 𝓔 Ax (.eqReg b L r r P) :=
  .reflReg (h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

/-- `refl`, for a label term, from a typing in any mode. -/
theorem CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) :
    CDer Sg 𝓔 Ax (.eqLab b L t t M) :=
  .reflLab (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e).toCDer

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode, with the
rules of its typing. -/
theorem CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  .exLab (hS _ rfl) .part (.narrowLab (hS _ rfl) .part
    (h.toMode_lab (hS _ rfl) (μ' := .part) fun e => nomatch e)
    (SubD.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ M)))

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode. -/
theorem CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDer Sg 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  (h.fixTotal_body_on hS ρ hρ).toCDer

/-- An equation between two bodies at the types of `fix↓` is one at the type of the loop. -/
theorem CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'} {t t' : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDer Sg 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDer Sg 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  .eqExLab (.eqNarrowLab e (SubD.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ M)))

end Follows

end Ref

end SSA.RunOrder
