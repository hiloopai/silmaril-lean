module

public import Silmaril.Formats.Compression.Lossless.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Reindex.Thms
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Silmaril.Proofs.Formats.Compression.Lossless.Carrier

/-! The forgetful functor is faithful. The fixed-carrier inclusion poset embeds
faithfully, onto exactly the morphisms whose map is the identity (the fibre
over `id_α`), and not fully. Lawful complete lattices below a lawful base land
in lawful objects. A plaintext map underlies a morphism exactly when pushing
forward along it stays below the target. -/

public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

universe u

/-- The forgetful functor is faithful. -/
theorem carrier_faithful {X Y : Coded.{u}} {f g : X ⟶ Y} (h : carrier.map f = carrier.map g) : f = g := by
  apply Proofs.Formats.Compression.Lossless.Carrier.carrier_faithful; assumption

/-- The fibre embedding is faithful. -/
theorem fibre_faithful (α : Type u) : (fibre α).Faithful := by
  apply Proofs.Formats.Compression.Lossless.Carrier.fibre_faithful

/-- A morphism between fibre objects is in the image of the embedding exactly
when its map is the identity. -/
theorem fibre_image_iff {α : Type u} {R S : Fibre α} (g : (fibre α).obj R ⟶ (fibre α).obj S) :
    (g : Coded.Hom _ _).map = id ↔ ∃ h : R ⟶ S, (fibre α).map h = g := by
  apply Proofs.Formats.Compression.Lossless.Carrier.fibre_image_iff

/-- An identity-carrier morphism exists exactly when the relations are included. -/
theorem id_hom_iff {α : Type u} {R S : Rel α} :
    (∃ g : (⟨α, R⟩ : Coded.{u}) ⟶ ⟨α, S⟩, (g : Coded.Hom _ _).map = id) ↔ R ≤ S := by
  apply Proofs.Formats.Compression.Lossless.Carrier.id_hom_iff

/-- The fibre embedding is not full: other maps can preserve an encoding. -/
theorem fibre_not_full : ¬ (fibre Bool).Full := by
  apply Proofs.Formats.Compression.Lossless.Carrier.fibre_not_full

/-- The lattice below `B` lands in the fibre over its carrier. -/
theorem below_obj {α : Type u} (B : Rel α) (R : Set.Iic B) : (below B).obj R = (fibre α).obj R.1 := rfl

/-- Below a lawful base, every embedded object is lawful. -/
theorem below_lawful {α : Type u} {B : Rel α} (lawful : B.Lawful) (R : Set.Iic B) :
    ((below B).obj R).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Carrier.below_lawful; assumption

/-- The embedding of the lattice below `B` is faithful. -/
theorem below_faithful {α : Type u} (B : Rel α) : (below B).Faithful := by
  apply Proofs.Formats.Compression.Lossless.Carrier.below_faithful

/-- Pushing an object forward keeps lawfulness. -/
theorem Coded.push_lawful {X : Coded.{u}} {β : Type u} (f : X.Carrier → β) (lawful : X.Lawful) :
    (X.push f).Lawful := by
  apply Proofs.Formats.Compression.Lossless.Carrier.push_lawful; assumption

/-- A plaintext map underlies a morphism exactly when its pushforward stays below the target. -/
theorem hom_map_iff {X Y : Coded.{u}} (f : X.Carrier → Y.Carrier) :
    (∃ g : X ⟶ Y, (g : Coded.Hom _ _).map = f) ↔ Rel.push f X.rel ≤ Y.rel := by
  apply Proofs.Formats.Compression.Lossless.Carrier.hom_map_iff

end Silmaril.Formats.Compression.Lossless
