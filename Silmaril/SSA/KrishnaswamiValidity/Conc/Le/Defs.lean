module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

/-- **`Γ | k : L ⊢ r ≤ r' : P`**, at the flag `b`: the equation `r ⊕ r' = r'`.  It is notation
(equations.md 4.11). -/
abbrev Graded.CJudg.le (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
    (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Graded.CJudg T 𝓔 :=
  .eqReg b L (CTm9BA.choice r r') r' P

/-- What the derivations of the order laws use: rules of the set `R`, at the flag `b` for the
rules of equality; weakening; the specification of `flip`; and three axioms of `flip`. -/
structure Graded.ChoiceRules (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop)
    (b : Bool) : Prop where
  /-- typing: `conseq` -/
  conseq : R false .conseq
  /-- typing: `op` -/
  op : R false .op
  /-- typing: `case` -/
  case : R false .case
  /-- weakening, (S2): the first hypothesis of `CDerOn.wk` beside `conseq` -/
  fresh : ∀ b, R b .congOpFresh → R b .eqConseq
  /-- weakening, (S2): the laws are closed under substitution -/
  lawSubst : ∀ b, R b .law → Graded.CLaw.SubstClosed 𝓔 Ax
  refl : R b .reflReg
  symm : R b .symmReg
  trans : R b .transReg
  eqConseq : R b .eqConseq
  congOp : R b .congOp
  congCase : R b .congCase
  sumEta : R b .sumEta
  law : R b .law
  /-- `{emp} flip() {emp}` -/
  spec : Sg.FlipEmp T
  /-- `flip-discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg)
    (P : CAssnD16 T Γ), Ax L (.op I.flip.op I.flip.unit r.wk) r P
  /-- `flip-swap` -/
  swap : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r r' : CTm9BA T Γ ξ l .reg)
    (P : CAssnD16 T Γ), Ax L (CTm9BA.choice r r') (CTm9BA.choice r' r) P
  /-- `flip-assoc` -/
  assoc : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
    (r₁ r₂ r₃ : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ),
    Ax L (CTm9BA.choice (CTm9BA.choice r₁ r₂) r₃) (CTm9BA.choice r₁ (CTm9BA.choice r₂ r₃)) P

variable {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- Weakening goes inside `∨` of effects. -/
theorem Graded.CEffAlg.wk_join (𝓔 : Graded.CEffAlg T) {A : S.Ty} (ε ε' : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.join ε ε') = 𝓔.join (𝓔.wk ε) (𝓔.wk ε') := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_join]

end Ref

end SSA
