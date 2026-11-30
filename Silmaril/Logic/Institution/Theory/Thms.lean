module

public import Silmaril.Logic.Institution.Theory.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Silmaril.Proofs.Logic.Institution.Theory.Binary

public section

namespace Silmaril.Logic.Institution.Theory

open CategoryTheory Limits

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

namespace Fiber

variable {S : Sign}

/-- An inclusion in the fiber is exactly the condition for a theory morphism over
the identity. -/
theorem mapsTo_id_iff (T U : Fiber I S) :
    Set.MapsTo (I.map (𝟙 S)).sen T.val U.val ↔ T ≤ U := by
  rw [I.map_id]
  exact Iff.rfl

/-- The product carrier is the intersection of the two closed sentence sets. -/
theorem product_sentences (T U : Fiber I S) :
    (productFan T U).pt.val = T.val ∩ U.val := rfl

/-- The coproduct carrier is the closure of the union of the closed sentence sets. -/
theorem coproduct_sentences (T U : Fiber I S) :
    (coproductCofan T U).pt.val = (I.obj S).closure (T.val ∪ U.val) := rfl

/-- The intersection fan is a product in the fixed-signature fiber. -/
def productFanIsLimit (T U : Fiber I S) : IsLimit (productFan T U) :=
  BinaryFan.IsLimit.mk _ (fun f g => homOfLE (le_inf (leOfHom f) (leOfHom g)))
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- The closed union cofan is a coproduct in the fixed-signature fiber. -/
def coproductCofanIsColimit (T U : Fiber I S) : IsColimit (coproductCofan T U) :=
  BinaryCofan.IsColimit.mk _ (fun f g => homOfLE (sup_le (leOfHom f) (leOfHom g)))
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)

end Fiber

/-- The product carrier is the intersection of the inverse images along the projections. -/
theorem product_sentences {T U : Theory I} (c : BinaryFan T.sig U.sig) :
    (productFan c).pt.sentences =
      (I.map c.fst).sen ⁻¹' T.sentences ∩ (I.map c.snd).sen ⁻¹' U.sentences := rfl

/-- The left inclusion of the lifted coproduct lies over the left signature inclusion. -/
@[simp]
theorem coproductCofan_inl_sig {T U : Theory I} (c : BinaryCofan T.sig U.sig) :
    (coproductCofan c).inl.hom.sig = c.inl :=
  Category.id_comp _

/-- The right inclusion of the lifted coproduct lies over the right signature inclusion. -/
@[simp]
theorem coproductCofan_inr_sig {T U : Theory I} (c : BinaryCofan T.sig U.sig) :
    (coproductCofan c).inr.hom.sig = c.inr :=
  Category.id_comp _

/-- The inverse-image intersection fan is a product whenever the input signature
fan is a product. -/
noncomputable def productFanIsLimit {T U : Theory I} {c : BinaryFan T.sig U.sig} (hc : IsLimit c) :
    IsLimit (productFan c) :=
  Proofs.Logic.Institution.Theory.productFanIsLimit hc

/-- The lifted coproduct has the closure of the union of the translated theories
as its sentences. -/
theorem coproduct_sentences {T U : Theory I} (c : BinaryCofan T.sig U.sig) :
    (coproductCofan c).pt.sentences =
      (I.obj c.pt).closure ((I.map c.inl).sen '' T.sentences ∪ (I.map c.inr).sen '' U.sentences) :=
  Proofs.Logic.Institution.Theory.coproduct_sentences c

/-- A signature coproduct lifts to a theory coproduct by the general colimit construction. -/
noncomputable def coproductCofanIsColimit {T U : Theory I} {c : BinaryCofan T.sig U.sig} (hc : IsColimit c) :
    IsColimit (coproductCofan c) :=
  Proofs.Logic.Institution.Theory.coproductCofanIsColimit hc

/-- The empty presentation gives a left adjoint to forgetting the theory. -/
noncomputable def leastTheoryAdjunction (I : Sign ⥤ Room.{w, m₁, m₂}) : leastTheory I ⊣ forget I :=
  Proofs.Logic.Institution.Theory.leastTheoryAdjunction I

/-- The theory of all sentences gives a right adjoint to forgetting the theory. -/
noncomputable def greatestTheoryAdjunction (I : Sign ⥤ Room.{w, m₁, m₂}) : forget I ⊣ greatestTheory I :=
  Proofs.Logic.Institution.Theory.greatestTheoryAdjunction I

/-- Two theories have a product exactly when their signatures have a product. -/
theorem hasBinaryProduct_iff (T U : Theory I) :
    HasBinaryProduct T U ↔ HasBinaryProduct T.sig U.sig :=
  Proofs.Logic.Institution.Theory.hasBinaryProduct_iff T U

/-- Two theories have a coproduct exactly when their signatures have a coproduct. -/
theorem hasBinaryCoproduct_iff (T U : Theory I) :
    HasBinaryCoproduct T U ↔ HasBinaryCoproduct T.sig U.sig :=
  Proofs.Logic.Institution.Theory.hasBinaryCoproduct_iff T U

end Silmaril.Logic.Institution.Theory
