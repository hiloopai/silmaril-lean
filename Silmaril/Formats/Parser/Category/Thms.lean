module

public import Silmaril.Formats.Parser.Category.Defs
public import Silmaril.Formats.Parser.Defs
public import Mathlib.CategoryTheory.Equivalence
import Silmaril.Proofs.Formats.Parser.Category

public section

/-!
# Laws of the parser categories with varying carrier and AST

Statements for `Silmaril.Formats.Parser.Category.Defs`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory
open Silmaril.Formats.Tokenization

universe u v

namespace ParseAST

/-! ## Functional squares -/

@[simp] theorem id_carrier (X : Obj.{u, v}) : (𝟙 X : X ⟶ X).carrier = id := rfl
@[simp] theorem id_ast (X : Obj.{u, v}) : (𝟙 X : X ⟶ X).ast = id := rfl
@[simp] theorem comp_carrier {X Y Z : Obj.{u, v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).carrier = g.carrier ∘ f.carrier := rfl
@[simp] theorem comp_ast {X Y Z : Obj.{u, v}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ast = g.ast ∘ f.ast := rfl

theorem obj_hom_ext {X Y : Obj.{u, v}} {f g : X ⟶ Y} (hc : f.carrier = g.carrier)
    (ha : f.ast = g.ast) : f = g := Hom.ext hc ha

/-- A square's soundness, as a fixed-level inequality over the source carrier. -/
theorem hom_sound_iff (X Y : Obj.{u, v}) (σ : X.S → Y.S) (f : X.A → Y.A) :
    (∀ ⦃s a⦄, X.rel s a → Y.rel (σ s) (f a)) ↔ map f X.rel ≤ pull (graph σ) Y.rel :=
  square_iff_map_le σ f X.rel Y.rel

/-- `cartesian σ T` is a cartesian morphism for `carrierFunctor`: a square into the
original parser whose carrier factors through `σ` factors uniquely through it. -/
theorem cartesian_lift {S S' : Type u} {A : Type v} (σ : S → S') (T : ParseAST S' A)
    {Z : Obj.{u, v}} (h : Z ⟶ ⟨S', A, T⟩) (k : Z.S → S) (hk : σ ∘ k = h.carrier) :
    ∃! l : Z ⟶ ⟨S, A, precomp σ T⟩, l.carrier = k ∧ l ≫ cartesian σ T = h :=
  Proofs.Formats.Parser.Category.cartesian_lift σ T h k hk

/-! ## Fixed carrier and the identity-on-carrier subcategory -/

namespace CarrierObj

@[simp] theorem id_ast {S : Type u} (X : CarrierObj.{u, v} S) : (𝟙 X : X ⟶ X).ast = id := rfl
@[simp] theorem comp_ast {S : Type u} {X Y Z : CarrierObj.{u, v} S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ast = g.ast ∘ f.ast := rfl

instance incl_faithful (S : Type u) : (incl.{u, v} S).Faithful where
  map_injective h := Hom.ext (congrArg ParseAST.Hom.ast h)

theorem incl_obj_injective (S : Type u) : Function.Injective (incl.{u, v} S).obj := by
  rintro ⟨A, R⟩ ⟨B, T⟩ h
  cases h; rfl

/-- The identity-carrier inclusion is not full. -/
theorem incl_not_full : ¬ (incl.{0, 0} Bool).Full :=
  Proofs.Formats.Parser.Category.carrierObj_incl_not_full

/-- Identity-carrier squares are exactly the image of `incl`. -/
theorem incl_map_of_carrier_eq_id {S : Type u} {X Y : CarrierObj.{u, v} S}
    (g : (incl S).obj X ⟶ (incl S).obj Y) (hg : g.carrier = id) :
    ∃ f : X ⟶ Y, (incl S).map f = g :=
  ⟨(IdCarrier.toCarrierObj S).map (⟨g, hg⟩ : IdCarrier.Hom X Y),
    ParseAST.Hom.ext hg.symm rfl⟩

theorem toIdCarrier_comp_toCarrierObj (S : Type u) :
    toIdCarrier.{u, v} S ⋙ IdCarrier.toCarrierObj S = 𝟭 _ := rfl

theorem toIdCarrier_comp_ι (S : Type u) :
    toIdCarrier.{u, v} S ⋙ IdCarrier.ι S = incl S := rfl

end CarrierObj

theorem IdCarrier.toCarrierObj_comp_toIdCarrier (S : Type u) :
    IdCarrier.toCarrierObj.{u, v} S ⋙ CarrierObj.toIdCarrier S = 𝟭 _ :=
  Proofs.Formats.Parser.Category.toCarrierObj_comp_toIdCarrier S

instance IdCarrier.ι_faithful (S : Type u) : (IdCarrier.ι.{u, v} S).Faithful where
  map_injective h := Subtype.ext h

/-- A fixed-carrier category is isomorphic to the identity-on-carrier subcategory:
`toIdCarrier` and `toCarrierObj` are mutually inverse functors. -/
def carrierObjIdCarrierEquiv (S : Type u) : CarrierObj.{u, v} S ≌ IdCarrier.{u, v} S :=
  .mk (CarrierObj.toIdCarrier S) (IdCarrier.toCarrierObj S)
    (eqToIso (CarrierObj.toIdCarrier_comp_toCarrierObj S).symm)
    (eqToIso (IdCarrier.toCarrierObj_comp_toIdCarrier S))

/-! ## The existing byte-level parser category -/

/-- The existing `ParserObj` category, as parsers from `Bytes`. -/
@[expose] def ParserObj.toCarrierObj : ParserObj.{u} ⥤ CarrierObj.{0, u} Bytes where
  obj X := ⟨X.AST, X.parse⟩
  map f := ⟨f.ast, f.preserves⟩

/-- Parsers from `Bytes`, as objects of the existing `ParserObj` category. -/
@[expose] def CarrierObj.toParserObj : CarrierObj.{0, u} Bytes ⥤ ParserObj.{u} where
  obj X := ⟨X.A, X.rel⟩
  map f := ⟨f.ast, f.sound⟩

theorem parserObj_toCarrierObj_comp :
    ParserObj.toCarrierObj.{u} ⋙ CarrierObj.toParserObj = 𝟭 _ := rfl

theorem carrierObj_toParserObj_comp :
    CarrierObj.toParserObj.{u} ⋙ ParserObj.toCarrierObj = 𝟭 _ := rfl

/-- The existing `ParserObj` is isomorphic to the fixed-carrier category over `Bytes`. -/
def parserObjEquiv : ParserObj.{u} ≌ CarrierObj.{0, u} Bytes :=
  .mk ParserObj.toCarrierObj CarrierObj.toParserObj
    (eqToIso parserObj_toCarrierObj_comp.symm) (eqToIso carrierObj_toParserObj_comp)

end ParseAST

/-! ## Fixed AST inside fixed carrier -/

namespace FixedAST

instance incl_faithful (S : Type u) (A : Type v) : (incl S A).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The fixed-AST inclusion is not full: `not` is a sound AST map `⊤ ⟶ ⊤`. -/
theorem incl_not_full : ¬ (incl.{0, 0} Unit Bool).Full :=
  Proofs.Formats.Parser.Category.fixedAST_incl_not_full

/-- Identity-on-AST maps are exactly the image of the fixed-AST inclusion. -/
theorem incl_map_of_ast_eq_id {S : Type u} {A : Type v} {X Y : FixedAST S A}
    (g : (incl S A).obj X ⟶ (incl S A).obj Y) (hg : g.ast = id) :
    ∃ f : X ⟶ Y, (incl S A).map f = g :=
  ⟨homOfLE fun s a h => by have := g.sound h; rw [hg] at this; exact this,
    ParseAST.CarrierObj.Hom.ext hg.symm⟩

end FixedAST

end Silmaril.Formats.Parser
