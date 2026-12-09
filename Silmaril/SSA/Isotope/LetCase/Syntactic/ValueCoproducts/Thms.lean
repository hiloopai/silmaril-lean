module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Values.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Initial.Thms

/-! # Finite coproducts of native values, and their preservation

In the native value category `Value τ Φ pe` (classes with a pure
representative):

- `valueCofanIsColimit`: `X + Y` with the pure injections `inl x` and `inr x`
  is a binary coproduct. Copairing `case x f g` of pure homs is pure, and its
  laws are those of the computation category, by faithfulness.
- `valueIsInitial`: `empty` is initial, with the pure `abort x`.
- `inclusion_preservesFiniteCoproducts`: the inclusion `Value ⥤ Obj` preserves
  finite coproducts, including the initial object. It sends the chosen native
  cofans and `empty` to the native coproducts and initial object of the
  computation category.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetCase.LocallyNameless (Pure)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

/-- The inclusion of values into computations: the identity on objects and the
underlying class on homs. It is reducible, so `(valueInclusion pe).obj X`
is `X.obj` for rewriting. -/
@[reducible, expose] def valueInclusion : Value τ Φ pe ⥤ Obj τ Φ pe where
  obj X := X.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Binary coproducts -/

/-- The left injection `x ↦ inl x`. -/
@[expose] def inlValue (X Y : Value τ Φ pe) : X ⟶ (⟨coprodObj pe X.obj Y.obj⟩ : Value τ Φ pe) :=
  valueHom pe ⟨.inl (.bv 0), .inl .bv⟩ (.inl .bv)

/-- The right injection `x ↦ inr x`. -/
@[expose] def inrValue (X Y : Value τ Φ pe) : Y ⟶ (⟨coprodObj pe X.obj Y.obj⟩ : Value τ Φ pe) :=
  valueHom pe ⟨.inr (.bv 0), .inr .bv⟩ (.inr .bv)

/-- Copairing of value homs, `x ↦ case x f g`. -/
@[expose] def descValue {X Y Z : Value τ Φ pe} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (⟨coprodObj pe X.obj Y.obj⟩ : Value τ Φ pe) ⟶ Z :=
  ⟨descHom pe f.hom g.hom, by
    obtain ⟨a, ha, hfa⟩ := f.property
    obtain ⟨b, hb, hgb⟩ := g.property
    exact ⟨⟨descTm a.1 b.1, descTm_hasType a.2 b.2⟩, .case .bv (ha.rename _) (hb.rename _),
      by rw [← hfa, ← hgb]; rfl⟩⟩

/-- The chosen binary cofan on `X + Y`. -/
@[expose] def valueCofan (X Y : Value τ Φ pe) : BinaryCofan X Y :=
  BinaryCofan.mk (inlValue pe X Y) (inrValue pe X Y)

/-- **`X + Y` is a binary coproduct in `Value`.** -/
@[expose] def valueCofanIsColimit (X Y : Value τ Φ pe) : IsColimit (valueCofan pe X Y) :=
  BinaryCofan.IsColimit.mk _ (fun f g => descValue pe f g)
    (fun f g => WideSubcategory.hom_ext _ (inl_descHom pe f.hom g.hom))
    (fun f g => WideSubcategory.hom_ext _ (inr_descHom pe f.hom g.hom))
    (fun f g m h₁ h₂ => by
      subst h₁ h₂
      exact WideSubcategory.hom_ext _ (eq_descHom pe m.hom))

instance Value.hasBinaryCoproducts : HasBinaryCoproducts (Value τ Φ pe) :=
  have : ∀ X Y : Value τ Φ pe, HasColimit (pair X Y) :=
    fun X Y => ⟨⟨⟨_, valueCofanIsColimit pe X Y⟩⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-! ## Initial object -/

/-- The empty object of `Value`. -/
@[expose] def emptyValue : Value τ Φ pe := ⟨emptyObj pe⟩

/-- `x ↦ abort x`. -/
@[expose] def abortValue (X : Value τ Φ pe) : emptyValue pe ⟶ X :=
  valueHom pe ⟨.abort (.bv 0), .abort .bv⟩ (.abort .bv)

/-- **`empty` is initial in `Value`.** -/
@[expose] def valueIsInitial : IsInitial (emptyValue (τ := τ) (Φ := Φ) pe) :=
  IsInitial.ofUniqueHom (abortValue pe) (fun _ f => WideSubcategory.hom_ext _ (eq_abortHom pe f.hom))

instance Value.hasInitial : HasInitial (Value τ Φ pe) := (valueIsInitial pe).hasInitial

/-- **`Value` has finite coproducts.** -/
instance Value.hasFiniteCoproducts : HasFiniteCoproducts (Value τ Φ pe) :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-! ## Preservation by the inclusion -/

instance valueInclusion_preservesColimit_pair (X Y : Value τ Φ pe) :
    PreservesColimit (pair X Y) (valueInclusion pe) :=
  preservesColimit_of_preserves_colimit_cocone (valueCofanIsColimit pe X Y)
    ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm (isColimit pe X.obj Y.obj))

instance valueInclusion_preservesBinaryCoproducts :
    PreservesColimitsOfShape (Discrete WalkingPair) (valueInclusion (τ := τ) (Φ := Φ) pe) where
  preservesColimit {K} := preservesColimit_of_iso_diagram _ (diagramIsoPair K).symm

instance valueInclusion_preservesInitial :
    PreservesColimit (Functor.empty.{0} (Value τ Φ pe)) (valueInclusion pe) :=
  preservesColimit_of_preserves_colimit_cocone (valueIsInitial pe)
    ((isColimitMapCoconeEmptyCoconeEquiv _ _).symm (isInitial pe))

/-- **The inclusion preserves finite coproducts**, including the initial object. -/
instance valueInclusion_preservesFiniteCoproducts :
    PreservesFiniteCoproducts (valueInclusion (τ := τ) (Φ := Φ) pe) :=
  have := preservesColimitsOfShape_pempty_of_preservesInitial (valueInclusion (τ := τ) (Φ := Φ) pe)
  ⟨fun n => PreservesFiniteCoproducts.of_preserves_binary_and_initial _ (Fin n)⟩

end Silmaril.Isotope.LetCase.Syntactic
