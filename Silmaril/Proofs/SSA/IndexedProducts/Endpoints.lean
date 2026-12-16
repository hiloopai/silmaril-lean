module

public import Silmaril.SSA.IndexedProducts.Endpoints

public section

namespace Silmaril.Proofs.SSA.IndexedProducts

open CategoryTheory Silmaril.SSA.IndexedProducts Categorical

universe u v w
variable {C : Type u} [Category.{v} C] {α : Type w} {p : Profile}

theorem nodeIso_trans {n : Nat} {D : Type*} [Category* D] {F G J : Fin n → D ⥤ C}
    (e : ∀ i, F i ≅ G i) (f : ∀ i, G i ≅ J i)
    {H K N : (Fin n → C) ⥤ C} (h : H ≅ K) (k : K ≅ N) :
    nodeIso e h ≪≫ nodeIso f k = nodeIso (fun i => e i ≪≫ f i) (h ≪≫ k) := by
  ext X
  let a : (Functor.pi' F).obj X ⟶ (Functor.pi' G).obj X := fun i => (e i).hom.app X
  let b : (Functor.pi' G).obj X ⟶ (Functor.pi' J).obj X := fun i => (f i).hom.app X
  change (H.map a ≫ h.hom.app _) ≫ K.map b ≫ k.hom.app _ =
    H.map (a ≫ b) ≫ h.hom.app _ ≫ k.hom.app _
  rw [Category.assoc, H.map_comp, Category.assoc, h.hom.naturality_assoc b]

theorem endpointIso_trans (L K N : Layout p C) (t : Shape p α) :
    endpointIso L K t ≪≫ endpointIso K N t = endpointIso L N t := by
  induction t with
  | atom => exact Iso.refl_trans _
  | prod s a ih =>
    refine (nodeIso_trans _ _ _ _).trans ?_
    rw [productComparison_trans, funext ih]
    rfl
  | sum s a ih =>
    refine (nodeIso_trans _ _ _ _).trans ?_
    rw [coproductComparison_trans, funext ih]
    rfl

theorem binaryEndpoint (B : BinaryChoices C) (t : Shape p α) (ρ : α → C) :
    (endpoint (binaryLayout B) t).obj ρ = t.eval B.algebra ρ := by
  induction t with
  | atom => rfl
  | prod _ _ ih => exact congrArg (fold B.one B.algebra.product) (funext ih)
  | sum _ _ ih => exact congrArg (fold B.zero B.algebra.coprod) (funext ih)

end Silmaril.Proofs.SSA.IndexedProducts
