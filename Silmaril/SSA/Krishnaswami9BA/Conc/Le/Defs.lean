module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Le.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement, as notation (notes/concurrent/equations.md 4.11, "Refinement")

`r ≤ r'` is notation for the equation `r ⊕ r' = r'`, with `r ⊕ r'` the choice of two regions
(`CTm.choice`, `Conc/TermPure.lean`).  The judgement of the calculus is `=`; nothing is added to it.

* `CJudg.le b L r r' P`: the judgement `Γ | k : L ⊢ r ≤ r' : P`, at the flag `b`.  It is the
  equation `.eqReg b L (CTm.choice r r') r' P`, by definition.
* `Specs.FlipEmp Sg T`: the specification of `flip` is `{emp} flip() {emp}`, in the form in which
  the typing of a choice uses it: a precondition has the precondition of `flip` beside it, and the
  postcondition of `flip` beside an assertion gives the assertion.
* `ChoiceRules Sg 𝓔 Ax R b`: what the derivations below use.  The set of rules `R` has `conseq`,
  `op` and `case` of typing and, at the flag `b`, `refl`, `symm`, `trans`, `conseq`, `cong-op`,
  `cong-case`, `+-η` and `law`; it has weakening ((S2), `CDerOn.wk`: the two hypotheses of that
  theorem); the specification of `flip` is as above; and `Ax` has three of the axioms of `flip`:
  `flip-discard`, `flip-swap`, `flip-assoc` (equations.md 4.7).  `flip-commute` is not used here.
* `CDerOn.choice`: the choice of two typed regions is typed.  `CDerOn.congChoice`: congruence
  for the choice (`cong-op`, `cong-case`).
* `CDerOn.choice_idem`, `choice_swap`, `choice_assoc`: `r ⊕ r = r`, by `+-η` and `flip-discard`;
  the two axioms, for typed regions.
* The order: `CDerOn.le_refl`, `le_trans`, `le_antisymm` (two `≤` give `=`), `le_of_eq`,
  `ge_of_eq` (`=` gives both `≤`), and `⊕` is the join: `le_choice_left`, `le_choice_right`,
  `choice_le`.

Typing is presupposed in the notes (equations.md 4.1); here each theorem takes the typings, in
the partial mode at any effect, of the regions that it compares.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T}

/-- **`Γ | k : L ⊢ r ≤ r' : P`**, at the flag `b`: the equation `r ⊕ r' = r'`.  It is notation
(equations.md 4.11). -/
abbrev CJudg9BA.le (b : Bool) {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l)
    (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : CJudg9BA T 𝓔 :=
  .eqReg b L (CTm9BA.choice r r') r' P

/-- The specification of `flip` is `{emp} flip() {emp}`, as the typing of a choice uses it: for
some logical argument, every assertion entails the precondition of `flip` beside itself, and the
postcondition of `flip` beside an assertion entails the assertion. -/
def SpecsD16.FlipEmp (Sg : SpecsD16 I) (T : ThrModelD16 I) : Prop :=
  ∀ {Γ : Ctx S} (ξ : Comp Γ) (P : CAssnD16 T Γ), ∃ e : Tm S .pure Γ (Sg.sp I.flip.op).G,
    P.Entails ((liftAD16 T ((Sg.sp I.flip.op).preAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P) ∧
    ((liftAD16 T ((Sg.sp I.flip.op).postAt (I.flip.unit (Γ := ξ.ctx)).lg e)).star P.wk).Entails P.wk

/-- What the derivations of the order laws use: rules of the set `R`, at the flag `b` for the
rules of equality; weakening; the specification of `flip`; and three axioms of `flip`. -/
structure ChoiceRules (Sg : SpecsD16 I) (𝓔 : CEffAlg9BA T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop)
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
  lawSubst : ∀ b, R b .law → CLaw9BA.SubstClosed 𝓔 Ax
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

/-- A weakened term, with a value for the newest variable that it does not have. -/
theorem CTm9BA.wk_substTop {K : S.CTy} {A A' : S.Ty} (r : CTm9BA T Γ ξ l K)
    (h : Tm S .pure (A :: ξ.ctx) A') : (r.wk (A := A')).substTop h = r.wk := by
  rw [CTm9BA.substTop, CTm9BA.wk_eq_subst, CTm9BA.subst_subst, MSubst.wkC_comp_consC, ← CTm9BA.wk_eq_subst]

/-- Weakening goes inside `∨` of effects. -/
theorem CEffAlg9BA.wk_join (𝓔 : CEffAlg9BA T) {A : S.Ty} (ε ε' : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.join ε ε') = 𝓔.join (𝓔.wk ε) (𝓔.wk ε') := by
  rw [𝓔.wk_eq, 𝓔.wk_eq, 𝓔.wk_eq, 𝓔.subst_join]

/-- The postcondition of `flip` beside an assertion, weakened by the variable of a branch, with
what the `case` knows: it entails the assertion, twice weakened. -/
theorem entails_branch {P : CAssnD16 T Γ} {A B : S.Ty} {Y : CAssnD16 T (A :: Γ)}
    {Z : CAssnD16 T (B :: A :: Γ)} (h : (Y.star (P.wk (A := A))).Entails P.wk) :
    (((Y.star (P.wk (A := A))).wk (A := B)).and Z).Entails P.wk.wk :=
  fun γ _ hw => h γ.1 hw.1

end Ref

end SSA
