module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Coproducts

/-! # Binary coproducts in the native LetCase syntactic category

On the native syntactic category of #7967 (one-variable LetCase terms modulo
repaired `AbortEquiv`), built from LetCase syntax only:

- `coprodObj X Y` has type `coprod X Y`. The injections `inlHom`, `inrHom`
  are `inl x` and `inr x`. The copairing `descHom f g` is
  `case x (underBinder f) (underBinder g)`.
- `inl_descHom`, `inr_descHom`: pure `letBeta` at the injection, then
  `caseBetaL`/`caseBetaR`.
- `descHom_inl_inr`: `caseEta`.
- `descHom_comp`: `bindLetCase`.
- `isColimit`: the cofan is a binary coproduct. Uniqueness follows from η and
  `descHom_comp`. `HasBinaryCoproducts` follows.
- `descHom_mono`: copairing is monotone in the repaired refinement order for
  substitution-closed primitive theories. `coprod_desc_mono` transfers this
  to Mathlib's chosen `coprod.desc`, which differs from `descHom` by the
  comparison isomorphism `coprodIso`. That is the copairing law of
  `FreydLaws`.

The initial object is in `LetCase.Syntactic.Initial`: every one-variable term
out of `empty` is equivalent to `abort` of the variable, by existing rules.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem desc_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {X Y Z : τ}
    {f f' g g' : Tm Empty Φ 1}
    (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Z) (hg : Refinement pe Γ₀ Q (.snoc .nil Y) g g' Z) :
    Refinement pe Γ₀ Q (.snoc .nil (coprod X Y)) (descTm f g) (descTm f' g') Z :=
  CoproductProofs.desc_congr pe hQ hf hg

/-- The coproduct object. -/
@[expose] def coprodObj (X Y : Obj τ Φ pe) : Obj τ Φ pe := ⟨coprod X.ty Y.ty⟩

/-- The left injection `x ↦ inl x`. -/
@[expose] def inlHom (X Y : Obj τ Φ pe) : X ⟶ coprodObj pe X Y :=
  Quotient.mk _ ⟨.inl (.bv 0), .inl .bv⟩

/-- The right injection `x ↦ inr x`. -/
@[expose] def inrHom (X Y : Obj τ Φ pe) : Y ⟶ coprodObj pe X Y :=
  Quotient.mk _ ⟨.inr (.bv 0), .inr .bv⟩

/-- Copairing `x ↦ case x f g`. -/
@[expose] def descHom {X Y Z : Obj τ Φ pe} : (X ⟶ Z) → (Y ⟶ Z) → (coprodObj pe X Y ⟶ Z) :=
  Quotient.map₂ (fun a b => ⟨descTm a.1 b.1, descTm_hasType a.2 b.2⟩)
    (fun _ _ ha _ _ hb => desc_congr pe (abortSequence_substClosed pe) ha hb)

theorem inl_descHom {X Y Z : Obj τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inlHom pe X Y ≫ descHom pe f g = f :=
  Quotient.inductionOn₂ f g fun a b => Quotient.sound (CoproductProofs.inl_desc pe a.2 b.2)

theorem inr_descHom {X Y Z : Obj τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inrHom pe X Y ≫ descHom pe f g = g :=
  Quotient.inductionOn₂ f g fun a b => Quotient.sound (CoproductProofs.inr_desc pe a.2 b.2)

theorem descHom_inl_inr (X Y : Obj τ Φ pe) :
    descHom pe (inlHom pe X Y) (inrHom pe X Y) = 𝟙 (coprodObj pe X Y) :=
  Quotient.sound (CoproductProofs.desc_eta pe)

theorem descHom_comp {X Y Z W : Obj τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    descHom pe f g ≫ h = descHom pe (f ≫ h) (g ≫ h) :=
  Quotient.inductionOn₃ f g h fun a b c => Quotient.sound (CoproductProofs.desc_comp pe a.2 b.2 c.2)

/-- Every map out of the coproduct is the copairing of its restrictions. -/
theorem eq_descHom {X Y Z : Obj τ Φ pe} (m : coprodObj pe X Y ⟶ Z) :
    m = descHom pe (inlHom pe X Y ≫ m) (inrHom pe X Y ≫ m) := by
  rw [← descHom_comp, descHom_inl_inr, Category.id_comp]

/-- The native binary cofan. -/
@[expose] def cofan (X Y : Obj τ Φ pe) : BinaryCofan X Y :=
  BinaryCofan.mk (inlHom pe X Y) (inrHom pe X Y)

/-- **The native cofan is a binary coproduct.** -/
@[expose] def isColimit (X Y : Obj τ Φ pe) : IsColimit (cofan pe X Y) :=
  BinaryCofan.IsColimit.mk _ (fun f g => descHom pe f g)
    (fun f g => inl_descHom pe f g) (fun f g => inr_descHom pe f g)
    (fun f g m h₁ h₂ => by
      subst h₁ h₂
      exact eq_descHom pe m)

instance hasBinaryCoproducts : HasBinaryCoproducts (Obj τ Φ pe) :=
  have : ∀ X Y : Obj τ Φ pe, HasColimit (pair X Y) := fun X Y => ⟨⟨⟨_, isColimit pe X Y⟩⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-- The native coproduct object agrees with the chosen one. -/
noncomputable def coprodIso (X Y : Obj τ Φ pe) : coprodObj pe X Y ≅ X ⨿ Y :=
  (isColimit pe X Y).coconePointUniqueUpToIso (colimit.isColimit _)

theorem coprod_desc_eq {X Y Z : Obj τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) :
    coprod.desc f g = (coprodIso pe X Y).inv ≫ descHom pe f g := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc, ← Category.assoc]
    have : (coprod.inl : X ⟶ X ⨿ Y) ≫ (coprodIso pe X Y).inv = inlHom pe X Y :=
      (isColimit pe X Y).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨WalkingPair.left⟩
    rw [this, inl_descHom]
  · rw [coprod.inr_desc, ← Category.assoc]
    have : (coprod.inr : Y ⟶ X ⨿ Y) ≫ (coprodIso pe X Y).inv = inrHom pe X Y :=
      (isColimit pe X Y).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨WalkingPair.right⟩
    rw [this, inr_descHom]

/-- **Copairing is monotone** for substitution-closed primitive theories. -/
theorem descHom_mono {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) {X Y Z : Obj τ Φ pe}
    {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : (order pe R X Z).le f f') (hg : (order pe R Y Z).le g g') :
    (order pe R (coprodObj pe X Y) Z).le (descHom pe f g) (descHom pe f' g') := by
  induction f using Quotient.inductionOn
  induction f' using Quotient.inductionOn
  induction g using Quotient.inductionOn
  induction g' using Quotient.inductionOn
  exact desc_congr pe (theory_substClosed pe hR) hf hg

/-- Mathlib's chosen copairing is monotone too. -/
theorem coprod_desc_mono {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) {X Y Z : Obj τ Φ pe}
    {f f' : X ⟶ Z} {g g' : Y ⟶ Z} (hf : (order pe R X Z).le f f') (hg : (order pe R Y Z).le g g') :
    (order pe R (X ⨿ Y) Z).le (coprod.desc f g) (coprod.desc f' g') := by
  rw [coprod_desc_eq, coprod_desc_eq]
  exact comp_mono pe hR ((order pe R _ _).le_refl _) (descHom_mono pe hR hf hg)

end Silmaril.Isotope.LetCase.Syntactic
