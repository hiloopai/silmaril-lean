module

public import Silmaril.SSA.FreydAction.RoundTrip

/-! # Comparing models using Krishnaswami's fixed-base indexed isomorphisms -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory Limits CartesianMonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J] [Distributive V]
  [CentralTensor J] [PreservesFiniteCoproducts J] {F : Freyd.{t} V}

namespace Representation

/-- Comparison in contexts. Sequencing duplicates the parameter and cases
use the pure distributor, as in the pinned action-to-indexed construction. -/
noncomputable def toIndexed (E : Representation J F) :
    F.toIndexed.Equiv (ofNative J).toIndexed where
  fwd f := E.hom _ _ f
  inv g := (E.hom _ _).symm g
  inv_fwd f := (E.hom _ _).symm_apply_apply f
  fwd_inv g := (E.hom _ _).apply_symm_apply g
  fwd_pure f := E.map_pure f
  fwd_reidx u f := by
    change E.hom _ _ (F.comp (F.J u) f) = J.map u ≫ E.hom _ _ f
    rw [E.map_comp (F.J u) f, E.map_pure]
  fwd_bind f g := by
    change E.hom _ _ (F.comp (F.J _) (F.comp (F.act _ f) g)) = _
    rw [E.map_comp, E.map_comp _ g, E.map_pure, E.map_act _ f]
    rfl
  fwd_case f g := by
    change E.hom _ _ (F.comp (F.J _) (F.copair f g)) = _
    rw [E.map_comp, E.map_pure, E.map_copair f g]
    rfl

/-- Composition and the action are recoverable from bind, reindexing and pure maps. -/
noncomputable def fromIndexed (e : F.toIndexed.Equiv (ofNative J).toIndexed) :
    Representation J F where
  hom _ _ := ⟨e.fwd, e.inv, e.inv_fwd, e.fwd_inv⟩
  map_pure f := e.fwd_pure f
  map_comp f g := by
    change e.fwd (F.comp f g) = (ofNative J).comp (e.fwd f) (e.fwd g)
    rw [Freyd.comp_eq_bind, (ofNative J).comp_eq_bind (e.fwd f) (e.fwd g)]
    exact (e.fwd_bind _ _).trans (congrArg _ (e.fwd_reidx _ _))
  map_act R {_ _} f := by
    change e.fwd (F.act R f) = (ofNative J).act R (e.fwd f)
    rw [Freyd.act_eq_bind, (ofNative J).act_eq_bind R (e.fwd f)]
    exact (e.fwd_bind _ _).trans (congrArg₂ _ (e.fwd_reidx _ _) (e.fwd_pure _))

end Representation

/-- Bijection on comparison data, retaining the two directions on every hom.
In particular every action presentation of the same native model is isomorphic
in Krishnaswami's sense to its extracted presentation. -/
noncomputable def comparisonEquiv (J : V ⥤ C) [FreydCategory J]
    [CentralTensor J] [PreservesFiniteCoproducts J] (F : Freyd.{t} V) :
    Representation J F ≃ F.toIndexed.Equiv (ofNative J).toIndexed where
  toFun := Representation.toIndexed
  invFun := Representation.fromIndexed
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recover an entire indexed model through its native presentation. -/
theorem indexedRoundTrip (K : IndexedFreyd.{t} V) :
    (roundTrip K.toFreyd).toIndexed = K := by
  rw [roundTrip_eq, K.toFreyd_toIndexed]

end SSA.FreydAction
