module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic

/-! # The native LetCase syntactic category and its refinement order

A first slice toward a native separating model for LetCase refinement with
nonempty primitive theories. Everything is LetCase syntax. Neither LetIter
nor iteration nor the LetIter embedding is used.

- `category`: the native syntactic category `Obj τ Φ pe`.
  - Identity: the variable.
  - Composition: `f ≫ g = let₁ f (underBinder g)`.
  - Homs: one-variable terms modulo repaired `AbortEquiv`.
  - Laws: `letEta`, pure `letBeta` at the variable, and `bindLet`.
- `order pe R`: the refinement preorder on these actual quotient homs:
  `Refinement` over `R` and abort sequencing between representatives. It is
  well defined because `AbortEquiv` is refinement over abort sequencing alone
  (`AbortEquiv.toLe`).
- `comp_mono`: for `R` closed under pure substitution (`SubstClosed`),
  composition is monotone. This is the first `FreydLaws` law; the renaming
  in composition needs `SubstClosed`.
- `mk_eq_iff`, `mk_le_iff`: equality and order of classes reflect
  `AbortEquiv` and `Refinement` of one-variable representatives.

Not yet built, needed for a separating `FreydLaws` model and native
completeness:
- the premonoidal tensor and monotone left whiskering;
- finite coproducts and monotone copairing;
- the value category and its Freyd functor;
- the type and instruction models and the denotation of derivations;
- reflection at arbitrary bound contexts (packing);
- the model hypotheses: typing coherence, shared tensor comparisons, a central
  unit and value interpretations of pure primitives.

Native model completeness, once built, is a statement about the direct
ordered distributive Freyd class. It does not imply, and is not implied by,
conservativity into strong Elgot models.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem comp_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {X Y Z : τ}
    {f f' : Tm Empty Φ 1} {g g' : Tm Empty Φ 1}
    (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) (hg : Refinement pe Γ₀ Q (.snoc .nil Y) g g' Z) :
    Refinement pe Γ₀ Q (.snoc .nil X) (.let₁ f (Tm.underBinder g)) (.let₁ f' (Tm.underBinder g')) Z :=
  SyntacticProofs.comp_congr pe hQ hf hg

theorem abortSequence_substClosed : SubstClosed pe (AbortSequence (Φ := Φ) Γ₀) :=
  SyntacticProofs.abortSequence_substClosed pe

theorem theory_substClosed {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) :
    SubstClosed pe (theory R) :=
  SyntacticProofs.theory_substClosed pe hR

theorem comp_id_equiv {X Y : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f Y) :
    AbortEquiv pe Γ₀ (.snoc .nil X) (.let₁ f (Tm.underBinder (.bv 0))) f Y :=
  SyntacticProofs.comp_id pe hf

theorem id_comp_equiv {X Y : τ} {g : Tm Empty Φ 1} (hg : HasType Φ Γ₀ (.snoc .nil X) g Y) :
    AbortEquiv pe Γ₀ (.snoc .nil X) (.let₁ (.bv 0) (Tm.underBinder g)) g Y :=
  SyntacticProofs.id_comp pe hg

theorem assoc_equiv {W X Y Z : τ} {f g h : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil W) f X) (hg : HasType Φ Γ₀ (.snoc .nil X) g Y)
    (hh : HasType Φ Γ₀ (.snoc .nil Y) h Z) :
    AbortEquiv pe Γ₀ (.snoc .nil W)
      (.let₁ (.let₁ f (Tm.underBinder g)) (Tm.underBinder h))
      (.let₁ f (Tm.underBinder (.let₁ g (Tm.underBinder h)))) Z :=
  SyntacticProofs.assoc pe hf hg hh

/-- The identity: the variable. -/
@[expose] def idHom (X : τ) : Hom Φ pe X X :=
  Quotient.mk _ ⟨.bv 0, .bv⟩

/-- Composition: bind the first computation and continue with the second. -/
@[expose] def compHom {X Y Z : τ} : Hom Φ pe X Y → Hom Φ pe Y Z → Hom Φ pe X Z :=
  Quotient.map₂ (fun f g => ⟨.let₁ f.1 (Tm.underBinder g.1), .let₁ f.2 (HasType.underBinder g.2)⟩)
    (fun _ _ hf _ _ hg => comp_congr pe (abortSequence_substClosed pe) hf hg)

/-- **The native LetCase syntactic category.** -/
instance category : Category (Obj τ Φ pe) where
  Hom X Y := Hom Φ pe X.ty Y.ty
  id X := idHom pe X.ty
  comp f g := compHom pe f g
  id_comp f := Quotient.inductionOn f fun a => Quotient.sound (id_comp_equiv pe a.2)
  comp_id f := Quotient.inductionOn f fun a => Quotient.sound (comp_id_equiv pe a.2)
  assoc f g h := Quotient.inductionOn₃ f g h fun a b c => Quotient.sound (assoc_equiv pe a.2 b.2 c.2)

theorem mk_eq_iff {X Y : τ} (a b : Carrier Φ X Y) :
    (Quotient.mk _ a : Hom Φ pe X Y) = Quotient.mk _ b ↔
      AbortEquiv pe Γ₀ (.snoc .nil X) a.1 b.1 Y :=
  Quotient.eq

variable {pe} in
/-- Repaired equivalence is contained in repaired refinement. -/
theorem AbortEquiv.toLe {R : TypedRelation Empty Φ τ} {n : Nat} {β : BoundCtx τ n}
    {a b : Tm Empty Φ n} {A : τ} (h : AbortEquiv pe Γ₀ β a b A) :
    Refinement pe Γ₀ (theory R) β a b A :=
  Refinement.monotone (fun s => Or.inr s) h

/-- Repaired refinement on classes of one-variable terms. -/
@[expose] def classLe (R : TypedRelation Empty Φ τ) {X Y : τ} :
    Hom Φ pe X Y → Hom Φ pe X Y → Prop :=
  Quotient.lift₂ (fun a b => Refinement pe Γ₀ (theory R) (.snoc .nil X) a.1 b.1 Y)
    fun _ _ _ _ ha hb => propext
      ⟨fun h => (AbortEquiv.toLe (AbortEquiv.symm ha)).trans (h.trans (AbortEquiv.toLe hb)),
        fun h => (AbortEquiv.toLe ha).trans (h.trans (AbortEquiv.toLe (AbortEquiv.symm hb)))⟩

/-- **The refinement preorder** on the native syntactic homs. -/
@[instance_reducible, expose] def order (R : TypedRelation Empty Φ τ) (X Y : Obj τ Φ pe) :
    Preorder (X ⟶ Y) where
  le f g := classLe pe R f g
  le_refl f := Quotient.inductionOn f fun a => Refinement.refl a.2
  le_trans f g k := Quotient.inductionOn₃ f g k fun _ _ _ h k => Refinement.trans h k

theorem mk_le_iff (R : TypedRelation Empty Φ τ) {X Y : Obj τ Φ pe} (a b : Carrier Φ X.ty Y.ty) :
    (order pe R X Y).le (Quotient.mk _ a) (Quotient.mk _ b) ↔
      Refinement pe Γ₀ (theory R) (.snoc .nil X.ty) a.1 b.1 Y.ty :=
  Iff.rfl

/-- **Composition is monotone** for substitution-closed primitive theories. -/
theorem comp_mono {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) {X Y Z : Obj τ Φ pe}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : (order pe R X Y).le f f') (hg : (order pe R Y Z).le g g') :
    (order pe R X Z).le (f ≫ g) (f' ≫ g') := by
  induction f using Quotient.inductionOn
  induction f' using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction g' using Quotient.inductionOn
  exact comp_congr pe (theory_substClosed pe hR) hf hg

end Silmaril.Isotope.LetCase.Syntactic
