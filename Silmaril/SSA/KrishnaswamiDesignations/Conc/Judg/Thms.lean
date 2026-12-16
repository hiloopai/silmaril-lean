module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Judg.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The forms of judgement.  `μ` is the mode of a typing.  `b` is the flag of an equation: `true`
where the laws of threads and locks may be used. -/
inductive CJudg (T : ThrModel I 𝒩) (𝓔 : CEffAlg T) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
      (r : CTm T Γ ξ l .reg)
      (P : CAssn T Γ) (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (μ : Mode) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t : CTm T Γ ξ l (.lab k))
      (M : LTyR T.parts Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
      (r r' : CTm T Γ ξ l .reg)
      (P : CAssn T Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} (L : LTyR T.parts Γ l)
      (t t' : CTm T Γ ξ l (.lab k)) (M : LTyR T.parts Γ k)

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : Specs I}

/-- The safety clause of a judgement in a moded safety relation: a typing is valid in the relation
of its mode.  For an equation: both sides are valid, in the relation of the partial mode. -/
def CJudg.SafeIn (𝒮 : Safety.Moded T Sg) : CJudg T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ L r r' P => (𝒮.rel .part).ValidReg L r P ∧ (𝒮.rel .part).ValidReg L r' P
  | .eqLab _ L t t' M => (𝒮.rel .part).ValidLab L t M ∧ (𝒮.rel .part).ValidLab L t' M

end SafeIn

end Ref

end SSA.Designated
