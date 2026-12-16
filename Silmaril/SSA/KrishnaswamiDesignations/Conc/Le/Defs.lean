module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Le.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-- **`Γ | k : L ⊢ r ≤ r' : P`**, at the flag `b`: the equation `r ⊕ r' = r'`.  It is notation
(equations.md 4.11). -/
noncomputable abbrev CJudg.le (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l)
    (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : CJudg T 𝓔 :=
  .eqReg b L (CTm.choice r r') r' P

/-- The specification of `flip` is `{emp} flip() {emp}`, as the typing of a choice uses it: for
some logical argument, every assertion entails the precondition of `flip` beside itself, and the
postcondition of `flip` beside an assertion entails the assertion. -/
def Specs.FlipEmp (Sg : Specs I) (T : ThrModel I 𝒩) : Prop :=
  ∀ {Γ : Ctx S} (ξ : Comp Γ) (P : CAssn T Γ), ∃ e : Tm S .pure Γ (Sg.sp I.flip.op).G,
    P.Entails ((liftA T ((Sg.sp I.flip.op).preAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P) ∧
    ((liftA T ((Sg.sp I.flip.op).postAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P.wk).Entails P.wk

/-- What the derivations of the order laws use: rules of the set `R`, at the flag `b` for the
rules of equality; weakening; the specification of `flip`; and three axioms of `flip`. -/
structure ChoiceRules (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop)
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
  spec : Sg.FlipEmp T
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

variable {Sg : Specs I} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S}
  {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- A weakened term, with a value for the newest variable that it does not have. -/
theorem CTm.wk_substTop {K : S.CTy} {A A' : S.Ty} (r : CTm T Γ ξ l K)
    (h : Tm S .pure (A :: ξ.ctx) A') : (r.wk (A := A')).substTop h = r.wk := by
  rw [CTm.substTop, CTm.wk_eq_subst, CTm.subst_subst, MSubst.wkC_comp_consC, ← CTm.wk_eq_subst]

/-- Weakening goes inside `∨` of effects. -/
theorem CEffAlg.wk_join (𝓔 : CEffAlg T) {A : S.Ty} (ε ε' : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.join ε ε') = 𝓔.join (𝓔.wk ε) (𝓔.wk ε') := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_join]

/-- The postcondition of `flip` beside an assertion, weakened by the variable of a branch, with
what the `case` knows: it entails the assertion, twice weakened. -/
theorem entails_branch {P : CAssn T Γ} {A B : S.Ty} {Y : CAssn T (A :: Γ)}
    {Z : CAssn T (B :: A :: Γ)} (h : (Y.star (P.wk (A := A))).Entails P.wk) :
    (((Y.star (P.wk (A := A))).wk (A := B)).and Z).Entails P.wk.wk :=
  fun γ _ hw => h γ.1 hw.1

end Ref

end SSA.Designated
