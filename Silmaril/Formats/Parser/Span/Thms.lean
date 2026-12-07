module

public import Silmaril.Formats.Parser.Span.Defs
import Silmaril.Proofs.Formats.Parser.Span

public section

/-!
# Laws of witness-carrying parsers

Erasure `ParseCST.support` sends span morphisms to inclusions, the identity span to
`relId` and the fiber-product composite to `relComp`.  Canonical spans `ofRel R`
are terminal among spans whose support is contained in `R`: maps into them are
unique, they exist exactly when the support is contained in `R`, and each factors
through the unit `toOfRel`.  Over fixed endpoints, a span morphism `X ⟶ Y` exists
exactly when `support X ≤ support Y`, so the preorder reflection of
`ParseCST S A` is the inclusion order on relations.  Erasure forgets witness
multiplicities: spans with one and with two witnesses for the same parse have
equal supports and are not isomorphic, so erasure of isomorphism classes is not
injective.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

namespace ParseCST

variable {S A B : Type u}

/-- The canonical span of a relation has that relation as its support. -/
theorem support_ofRel (R : S → A → Prop) : support (ofRel R) = R :=
  Proofs.Formats.Parser.Span.support_ofRel R

/-- Maps into a canonical span are unique. -/
theorem hom_ofRel_ext {X : ParseCST S A} {R : S → A → Prop} (f g : X ⟶ ofRel R) : f = g :=
  Proofs.Formats.Parser.Span.hom_ofRel_ext f g

instance {X : ParseCST S A} {R : S → A → Prop} : Subsingleton (X ⟶ ofRel R) :=
  ⟨hom_ofRel_ext⟩

/-- A map into a canonical span bounds the support. -/
theorem support_le_of_hom_ofRel {X : ParseCST S A} {R : S → A → Prop} (f : X ⟶ ofRel R) :
    support X ≤ R :=
  Proofs.Formats.Parser.Span.support_le_of_hom_ofRel f

/-- Support/canonical correspondence at fixed endpoints. -/
def homOfRelEquiv (X : ParseCST S A) (R : S → A → Prop) : (X ⟶ ofRel R) ≃ PLift (support X ≤ R) where
  toFun f := ⟨support_le_of_hom_ofRel f⟩
  invFun h := ofRelLift X h.down
  left_inv _ := hom_ofRel_ext _ _
  right_inv _ := rfl

/-- Every map into a canonical span factors through the unit `toOfRel`. -/
theorem factor_toOfRel {X : ParseCST S A} {R : S → A → Prop} (f : X ⟶ ofRel R) :
    f = toOfRel X ≫ ofRelMap (support_le_of_hom_ofRel f) :=
  hom_ofRel_ext _ _

/-- Over fixed endpoints, span morphisms exist exactly between spans with included
supports.  The witness map is chosen, so this uses `Classical.choice`. -/
theorem nonempty_hom_iff_support_le {X Y : ParseCST S A} :
    Nonempty (X ⟶ Y) ↔ support X ≤ support Y :=
  Proofs.Formats.Parser.Span.nonempty_hom_iff_support_le

/-- Erasure of the identity span is the identity relation. -/
theorem support_id (A : Type u) : support (ParseCST.id A) = relId :=
  Proofs.Formats.Parser.Span.support_id A

/-- Erasure of a fiber-product composite is relational composition. -/
theorem support_comp (X : ParseCST S A) (Y : ParseCST A B) :
    support (comp X Y) = relComp (support X) (support Y) :=
  Proofs.Formats.Parser.Span.support_comp X Y

/-- Erasure forgets witness multiplicities: two non-isomorphic spans can have the
same support. -/
theorem multiplicity_forgotten :
    ∃ X Y : ParseCST PUnit.{u + 1} PUnit.{u + 1}, support X = support Y ∧ ¬ Nonempty (X ≅ Y) :=
  Proofs.Formats.Parser.Span.multiplicity_forgotten

@[simp] theorem IsoClass.support_mk (X : ParseCST S A) :
    IsoClass.support ⟦X⟧ = ParseCST.support X := rfl

/-- Erasure of isomorphism classes is not injective. -/
theorem IsoClass.support_not_injective :
    ¬ Function.Injective (IsoClass.support : IsoClass PUnit.{u + 1} PUnit.{u + 1} → _) :=
  Proofs.Formats.Parser.Span.isoClass_support_not_injective

end ParseCST

namespace SpanClass

/-- Erasure of the classifying category preserves identities. -/
theorem support_id (X : SpanClass.{u}) : ParseCST.IsoClass.support (𝟙 X) = relId :=
  Proofs.Formats.Parser.Span.spanClass_support_id X

/-- Erasure of the classifying category preserves composition. -/
theorem support_comp {X Y Z : SpanClass.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ParseCST.IsoClass.support (f ≫ g) =
      relComp (ParseCST.IsoClass.support f) (ParseCST.IsoClass.support g) :=
  Proofs.Formats.Parser.Span.spanClass_support_comp f g

end SpanClass

namespace SpanObj

/-- Bicategorical composition of 1-cells is the fiber product of witnesses. -/
@[simp] theorem comp_def {X Y Z : SpanObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ParseCST.comp f g := rfl

/-- The bicategorical identity 1-cell is the identity span. -/
@[simp] theorem id_def (X : SpanObj.{u}) : 𝟙 X = ParseCST.id X.carrier := rfl

end SpanObj

end Silmaril.Formats.Parser
