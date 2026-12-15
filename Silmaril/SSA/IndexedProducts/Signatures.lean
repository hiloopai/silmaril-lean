module

public import Silmaril.SSA.IndexedProducts.Institution
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Changing presentation of signatures

The induced category uses all and only arrows between expanded signatures.
Signature round trips in this category are isomorphisms. The equations
below identify the resulting sentence maps and model reducts jointly.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

open CategoryTheory Silmaril.Logic.Institution

universe u v u' v' w m n

namespace Split

variable {R : Type u} {N : Type u'} [Category.{v'} N] (s : Split R N)

/-- Keep the raw signature objects and take maps between their normal forms. -/
abbrev Sign := InducedCategory N s.expand

def quoteFunctor : N ⥤ s.Sign where
  obj := s.quote
  map {X Y} f :=
    InducedCategory.homMk (eqToHom (s.expand_quote X) ≫ f ≫ eqToHom (s.expand_quote Y).symm)
  map_id X := by apply InducedCategory.hom_ext; simp
  map_comp f g := by apply InducedCategory.hom_ext; simp

/-- The inverse functor uses the supplied quotation, including on objects. -/
def signatureEquivalence : s.Sign ≌ N where
  functor := inducedFunctor s.expand
  inverse := s.quoteFunctor
  unitIso := NatIso.ofComponents
    (fun X => InducedCategory.isoMk (eqToIso (s.expand_quote (s.expand X)).symm))
    (fun f => by apply InducedCategory.hom_ext; simp [quoteFunctor])
  counitIso := NatIso.ofComponents (fun X => eqToIso (s.expand_quote X))
    (fun f => by simp [quoteFunctor])
  functor_unitIso_comp X := by simp [quoteFunctor]

end Split

variable {S : Type u} [Category.{v} S] {T : Type u'} [Category.{v'} T]
    (E : S ≌ T) {I : S ⥤ Room.{w,m,n}} {J : T ⥤ Room.{w,m,n}} (e : I ≅ E.functor ⋙ J)

/-- Reverse a natural institution isomorphism over equivalent signature categories. -/
def reverseIso : J ≅ E.inverse ⋙ I :=
  (E.invFunIdAssoc J).symm ≪≫ Functor.isoWhiskerLeft E.inverse e.symm

/-- Both sentences and model morphisms return along the signature unit. -/
theorem forward_reverse (X : S) :
    e.hom.app X ≫ (reverseIso E e).hom.app (E.functor.obj X) = I.map (E.unit.app X) := by
  simp [reverseIso, E.counitInv_app_functor, ← Functor.comp_map]

theorem reverse_forward (Y : T) :
    (reverseIso E e).hom.app Y ≫ e.hom.app (E.inverse.obj Y) = J.map (E.counitInv.app Y) := by
  simp [reverseIso]

/-- Lift an isomorphism on normalized signatures to raw signatures with induced arrows. -/
def Split.reindexIso {R : Type u} (s : Split R T) {K : T ⥤ Room.{w,m,n}} (k : K ≅ J) :
    inducedFunctor s.expand ⋙ K ≅ s.signatureEquivalence.functor ⋙ J :=
  Functor.isoWhiskerLeft (inducedFunctor s.expand) k

end Silmaril.SSA.IndexedProducts
