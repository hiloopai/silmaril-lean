module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- The same of the specifications of the calculus with threads: for some annotation with the
side condition and some logical argument, every assertion entails the precondition of `flip`
beside itself, the exchange leaves the assertion, and the postcondition of `flip` beside the
assertion entails the assertion. -/
def OpSpecs.FlipEmp (Sg : OpSpecs T) : Prop :=
  ∀ {Γ : Ctx S} (ξ : Comp Γ) (P : CAssn T Γ), ∃ (a : (Sg.sp I.flip.op).AnnIn Γ)
    (e : Tm S .pure Γ (Sg.sp I.flip.op).G),
    (∀ γ, (Sg.sp I.flip.op).side (a.at γ)) ∧
    OpSpec.Exch a (I.flip.unit (Γ := ξ.ctx)).lg e P P.wk ∧
    P.Entails ((OpSpec.preAt a (I.flip.unit (Γ := ξ.ctx)).lg e).star P) ∧
    ((OpSpec.postAt a (I.flip.unit (Γ := ξ.ctx)).lg e).star P.wk).Entails P.wk

/-- What the derivations of the order laws use: rules of the set `R`, at the flag `b` for the
rules of equality; weakening; the specification of `flip`; and three axioms of `flip`. -/
structure ChoiceRules (Sg : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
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
  lawSubst : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax
  refl : R b .reflReg
  symm : R b .symmReg
  trans : R b .transReg
  eqConseq : R b .eqConseq
  congOp : R b .congOp
  congCase : R b .congCase
  sumEta : R b .sumEta
  law : R b .law
  /-- `{emp} flip() {emp}` -/
  spec : Sg.FlipEmp
  /-- `flip-discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ), Ax L (.op I.flip.op I.flip.unit r.wk) r P
  /-- `flip-swap` -/
  swap : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg)
    (P : CAssn T Γ), Ax L (CTm.choice r r') (CTm.choice r' r) P
  /-- `flip-assoc` -/
  assoc : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
    (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ),
    Ax L (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P

end Ref

end SSA.Specified
