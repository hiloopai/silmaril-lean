module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Judg.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive Graded.CJudg (T : ThrModelD16 I) (𝓔 : Graded.CEffAlg T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
      (r : CTm9BA T Γ ξ l .reg)
      (P : CAssnD16 T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (t : CTm9BA T Γ ξ l (.lab k))
      (M : LTyRD16 T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
      (r r' : CTm9BA T Γ ξ l .reg)
      (P : CAssnD16 T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyRD16 T.parts Γ l)
      (t t' : CTm9BA T Γ ξ l (.lab k)) (M : LTyRD16 T.parts Γ k)

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : SpecsD16 I}

/-- The safety clause of a judgement in a moded safety relation: a typing is valid in the relation
of its mode.  For an equation: both sides are valid, in the relation of the partial mode. -/
def Graded.CJudg.SafeIn (𝒮 : Safety.Moded T Sg) : Graded.CJudg T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ L r r' P => (𝒮.rel .part).ValidReg L r P ∧ (𝒮.rel .part).ValidReg L r' P
  | .eqLab _ L t t' M => (𝒮.rel .part).ValidLab L t M ∧ (𝒮.rel .part).ValidLab L t' M

end SafeIn

end Ref

end SSA
