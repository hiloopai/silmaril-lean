module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Le.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/Le.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- What the derivations of the order laws use: rules of the set `R`, at the flag `b` for the
rules of equality; weakening; the specification of `flip`; and three axioms of `flip`. -/
structure ChoiceRules (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRule → Prop)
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
  lawSubst : ∀ b, R b .law → Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax
  refl : R b .reflReg
  symm : R b .symmReg
  trans : R b .transReg
  eqConseq : R b .eqConseq
  congOp : R b .congOp
  congCase : R b .congCase
  sumEta : R b .sumEta
  law : R b .law
  /-- `{emp} flip() {emp}` -/
  spec : 𝒪.FlipEmp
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

end SSA.V029ee33c
