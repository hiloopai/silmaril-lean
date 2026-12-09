module

public import Silmaril.Formats.Parser.CST.Defs
public import Silmaril.Formats.Parser.Span.Thms
public import Mathlib.CategoryTheory.Equivalence
import Silmaril.Proofs.Formats.Parser.CST

public section

/-!
# Subcategory isomorphisms and fixed-endpoint erasure

`ParseCSTOver S` is isomorphic to the identity-on-carrier subcategory
`ParseCSTOver.CarrierIdSub S` of `ParseCSTTotal`, and `ParseCST S A` is isomorphic
to the identity-on-AST subcategory `ParseCST.AstIdSub S A` of `ParseCSTOver S`.
Both isomorphisms are strict: the comparison functors compose to identity functors
by equality, not merely up to natural isomorphism.  The inclusions are injective on
objects, faithful, and hit exactly the morphisms whose map on the fixed endpoint
is the identity.

At fixed endpoints, `ParseCST.erase` and `ParseCST.canonical` satisfy the
support/canonical correspondence
`((erase S A).obj X ⟶ R) ≃ (X ⟶ (canonical S A).obj R)`, and erasure after
the canonical span is the identity on objects.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

universe u

namespace ParseCSTOver

theorem toCarrierIdSub_comp_ofCarrierIdSub (S : Type u) :
    toCarrierIdSub S ⋙ ofCarrierIdSub S = 𝟭 _ :=
  Proofs.Formats.Parser.CST.toCarrierIdSub_comp_ofCarrierIdSub S

theorem ofCarrierIdSub_comp_toCarrierIdSub (S : Type u) :
    ofCarrierIdSub S ⋙ toCarrierIdSub S = 𝟭 _ :=
  Proofs.Formats.Parser.CST.ofCarrierIdSub_comp_toCarrierIdSub S

/-- Fixed-carrier parsers are the identity-on-carrier subcategory of `ParseCSTTotal`. -/
def carrierIdSubEquiv (S : Type u) : ParseCSTOver S ≌ CarrierIdSub S :=
  CategoryTheory.Equivalence.mk (toCarrierIdSub S) (ofCarrierIdSub S)
    (eqToIso (toCarrierIdSub_comp_ofCarrierIdSub S).symm)
    (eqToIso (ofCarrierIdSub_comp_toCarrierIdSub S))

theorem toTotalObj_injective (S : Type u) : Function.Injective (toTotalObj (S := S)) :=
  Proofs.Formats.Parser.CST.toTotalObj_injective S

/-- Every parser with carrier `S` is in the image of `toTotal S`. -/
theorem exists_toTotalObj {S : Type u} (X : ParseCSTTotal.{u}) (h : X.Src = S) :
    ∃ Y : ParseCSTOver S, toTotalObj Y = X :=
  Proofs.Formats.Parser.CST.exists_toTotalObj X h

instance (S : Type u) : (toTotal S).Faithful where
  map_injective h := hom_ext (congrArg ParseCSTTotal.Hom.ast h)
    (congrArg ParseCSTTotal.Hom.cst h)

@[simp] theorem toTotal_map_src {S : Type u} {X Y : ParseCSTOver S} (f : X ⟶ Y) :
    ((toTotal S).map f).src = id := rfl

/-- The image of `toTotal S` on homs is exactly the identity-on-carrier morphisms. -/
theorem exists_toTotal_map {S : Type u} {X Y : ParseCSTOver S}
    (f : toTotalObj X ⟶ toTotalObj Y) (h : f.src = id) :
    ∃ g : X ⟶ Y, (toTotal S).map g = f :=
  Proofs.Formats.Parser.CST.exists_toTotal_map f h

end ParseCSTOver

namespace ParseCST

theorem toAstIdSub_comp_ofAstIdSub (S A : Type u) :
    toAstIdSub S A ⋙ ofAstIdSub S A = 𝟭 _ :=
  Proofs.Formats.Parser.CST.toAstIdSub_comp_ofAstIdSub S A

theorem ofAstIdSub_comp_toAstIdSub (S A : Type u) :
    ofAstIdSub S A ⋙ toAstIdSub S A = 𝟭 _ :=
  Proofs.Formats.Parser.CST.ofAstIdSub_comp_toAstIdSub S A

/-- Fixed-(carrier, AST) parsers are the identity-on-AST subcategory of `ParseCSTOver S`. -/
def astIdSubEquiv (S A : Type u) : ParseCST S A ≌ AstIdSub S A :=
  CategoryTheory.Equivalence.mk (toAstIdSub S A) (ofAstIdSub S A)
    (eqToIso (toAstIdSub_comp_ofAstIdSub S A).symm)
    (eqToIso (ofAstIdSub_comp_toAstIdSub S A))

theorem toOverObj_injective (S A : Type u) :
    Function.Injective (toOverObj (S := S) (A := A)) :=
  Proofs.Formats.Parser.CST.toOverObj_injective S A

instance (S A : Type u) : (toOver S A).Faithful where
  map_injective h := hom_ext (congrArg ParseCSTOver.Hom.cst h)

@[simp] theorem toOver_map_ast {S A : Type u} {X Y : ParseCST S A} (f : X ⟶ Y) :
    ((toOver S A).map f).ast = id := rfl

/-- The image of `toOver S A` on homs is exactly the identity-on-AST morphisms. -/
theorem exists_toOver_map {S A : Type u} {X Y : ParseCST S A}
    (f : toOverObj X ⟶ toOverObj Y) (h : f.ast = id) :
    ∃ g : X ⟶ Y, (toOver S A).map g = f :=
  Proofs.Formats.Parser.CST.exists_toOver_map f h

/-- Erasure after the canonical span is the identity on objects. -/
theorem erase_obj_canonical (S A : Type u) (R : SupportRel S A) :
    (erase S A).obj ((canonical S A).obj R) = R :=
  congrArg SupportRel.ofFun (support_ofRel R.rel)

/-- Support/canonical correspondence at fixed endpoints: erasure is left adjoint to
the canonical span on hom-sets. -/
def eraseCanonicalHomEquiv {S A : Type u} (X : ParseCST S A) (R : SupportRel S A) :
    ((erase S A).obj X ⟶ R) ≃ (X ⟶ (canonical S A).obj R) where
  toFun h := ofRelLift X (leOfHom h)
  invFun f := homOfLE (support_le_of_hom_ofRel f)
  left_inv _ := rfl
  right_inv _ := hom_ofRel_ext _ _

end ParseCST

end Silmaril.Formats.Parser
