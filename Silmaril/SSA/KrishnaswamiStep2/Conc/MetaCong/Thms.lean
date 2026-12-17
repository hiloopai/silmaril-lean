module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaCong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

namespace CEffAlg

variable {Γ : Ctx S} {ξ : Comp Γ}

/-- (F10) for an effect with the predicates of a weakened one. -/
theorem wkBound_of {A : S.Ty} (P : CAssn T (A :: Γ)) {ε : 𝓔.E Γ} {ε' : 𝓔.E (A :: Γ)}
    (f : (𝓔.fx ε').le (𝓔.fx (𝓔.wk (A := A) ε))) :
    ∃ δ : 𝓔.E Γ, 𝓔.le P ε' (𝓔.wk δ) ∧ (𝓔.fx δ).le (𝓔.fx ε) :=
  proof_wkBound_of P f

/-- The predicates of a sequence, in its second effect. -/
theorem fx_seq_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.seq g δ)).le (𝓔.fx (𝓔.seq g ε)) :=
  proof_fx_seq_right g f

/-- The predicates of a sequence, in its first effect. -/
theorem fx_seq_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.seq δ g)).le (𝓔.fx (𝓔.seq ε g)) :=
  proof_fx_seq_left f g

/-- The predicates of a join, in its first effect. -/
theorem fx_join_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.join δ g)).le (𝓔.fx (𝓔.join ε g)) :=
  proof_fx_join_left f g

/-- The predicates of a join, in its second effect. -/
theorem fx_join_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.join g δ)).le (𝓔.fx (𝓔.join g ε)) :=
  proof_fx_join_right g f

/-- A join of two effects with the predicates of `φ` has them. -/
theorem fx_join_le {ε₁ ε₂ : 𝓔.E Γ} {φ : Fx} (f₁ : (𝓔.fx ε₁).le φ) (f₂ : (𝓔.fx ε₂).le φ) :
    (𝓔.fx (𝓔.join ε₁ ε₂)).le φ :=
  proof_fx_join_le f₁ f₂

end CEffAlg

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `refl`, from a typing in any mode. -/
theorem CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : CDer 𝒪 𝓔 Ax (.eqReg b L r r P) :=
  CDerOn.proof_eqRefl_reg hS h

/-- `refl`, for a label term, from a typing in any mode. -/
theorem CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t M) :=
  CDerOn.proof_eqRefl_lab hS h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode, with the
rules of its typing. -/
theorem CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  CDerOn.proof_fixTotal_body_on hS ρ hρ h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode. -/
theorem CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDer 𝒪 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  CDerOn.proof_fixTotal_body hS ρ hρ h

/-- An equation between two bodies at the types of `fix↓` is one at the type of the loop. -/
theorem CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'} {t t' : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDer 𝒪 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  CDer.proof_fixTotal_eq ρ hρ e

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → j.Follows 𝒪 Ax R b ν Rel)

include hS hI hE hE' hP hsub hb

/-- **An equation follows a typing through a context.**  If the equation follows every typing
for `Rel`, it does for a step of `Rel` at a subterm, under the formers of λ_lab and
`observe`. -/
theorem CDerOn.follows {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    j.Follows 𝒪 Ax R b ν fun _ _ _ _ => CTm.Cong Rel :=
  CDerOn.proof_follows hS hI hE hE' hP hsub hb h

/-- **Several steps, for a region**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode `ν`,
at an effect with the predicates of the first. -/
theorem CDerOn.follows_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel r r') :
    CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.proof_follows_steps_reg hS hI hE hE' hP hsub hb h hν hs

/-- **Several steps, for a label term**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode
`ν`. -/
theorem CDerOn.follows_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel t t') :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) :=
  CDerOn.proof_follows_steps_lab hS hI hE hE' hP hsub hb h hν hs

end Follows

end Ref

end SSA.Vff77e904
