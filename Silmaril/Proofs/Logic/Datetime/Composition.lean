module

public import Silmaril.Logic.Datetime.Defs

public section

namespace Silmaril.Proofs.Logic.Datetime

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments Silmaril.Logic.Datetime

variable {S T U : Signature} {Instant Local Offset : Type}

theorem reduct_id (M : Model S Instant Local Offset) : M.reduct (𝟙 S) = M := by
  cases M
  apply congrArg Model.mk
  funext enabled zone
  cases zone <;> rfl

theorem reduct_comp (f : S ⟶ T) (g : T ⟶ U) (M : Model U Instant Local Offset) :
    M.reduct (f ≫ g) = (M.reduct g).reduct f := by
  apply congrArg Model.mk
  funext enabled zone
  cases zone <;> rfl

private theorem mapAtom_id (a : Atom S Instant Local Offset) : a.map (𝟙 S) = a := by
  obtain ⟨enabled, zone, observation⟩ := a
  cases zone <;> rfl

private theorem mapAtom_comp (f : S ⟶ T) (g : T ⟶ U) (a : Atom S Instant Local Offset) :
    a.map (f ≫ g) = (a.map f).map g := by
  obtain ⟨enabled, zone, observation⟩ := a
  cases zone <;> rfl

theorem translate_id (φ : Sentence S Instant Local Offset) :
    (corridor Instant Local Offset (𝟙 S)).sen φ = φ := by
  change φ.map (Atom.map (𝟙 S)) = φ
  rw [show Atom.map (𝟙 S) = id from funext mapAtom_id, neg_map_id]

theorem translate_comp (f : S ⟶ T) (g : T ⟶ U) (φ : Sentence S Instant Local Offset) :
    (corridor Instant Local Offset (f ≫ g)).sen φ =
      (corridor Instant Local Offset g).sen ((corridor Instant Local Offset f).sen φ) := by
  change φ.map (Atom.map (f ≫ g)) = (φ.map (Atom.map f)).map (Atom.map g)
  rw [show Atom.map (f ≫ g) = Atom.map g ∘ Atom.map f from funext (mapAtom_comp f g), neg_map_comp]

theorem corridor_id (Instant Local Offset : Type) (S : Signature) :
    corridor Instant Local Offset (𝟙 S) = 𝟙 (room Instant Local Offset S) := by
  apply Room.hom_ext
  · funext φ
    exact translate_id φ
  · apply Discrete.functor_ext
    intro M
    exact congrArg Discrete.mk (reduct_id M)

theorem corridor_comp (Instant Local Offset : Type) (f : S ⟶ T) (g : T ⟶ U) :
    corridor Instant Local Offset (f ≫ g) =
      corridor Instant Local Offset f ≫ corridor Instant Local Offset g := by
  apply Room.hom_ext
  · funext φ
    exact translate_comp f g φ
  · apply Discrete.functor_ext
    intro M
    exact congrArg Discrete.mk (reduct_comp f g M)

theorem mustResolve_singleton_iff (Z : ZoneSemantics Instant Local) (wall : Local) (i : Instant) :
    Z.MustResolve wall {i} ↔ Z.candidates wall = {i} := by
  constructor
  · rintro ⟨⟨j, hj⟩, hsub⟩
    have hji : j = i := Set.mem_singleton_iff.mp (hsub hj)
    subst j
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hj)
  · intro h
    rw [ZoneSemantics.MustResolve, h]
    exact ⟨⟨i, rfl⟩, fun _ hi => hi⟩

end Silmaril.Proofs.Logic.Datetime
