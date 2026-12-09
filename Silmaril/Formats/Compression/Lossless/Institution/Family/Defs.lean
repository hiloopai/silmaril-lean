module

public import Silmaril.Formats.Compression.Lossless.Institution.Defs
public import Silmaril.Formats.Compression.Lossless.Category.Defs

/-! # Bridge: institution models and named families

A model of the named-lawful-family institution (`Inst.Model α A`) assigns a
lawful code to each name. A `NamedFamily α` assigns a relation to each name.

- `Model.toNamedFamily` keeps each code's relation.
- `Model.ofNamedFamily F h` recovers a model from a named family `F` that is
  pointwise lawful (`h : F.Lawful`), over the signature `⟨F.Names⟩`. The two
  are inverse on the nose (`Thms`).
- `NamedFamily.Hom.sig f` is the name renaming that a family morphism induces,
  as a signature morphism.

Two laws are kept distinct:

- **Widening** (`Thms.sat_of_hom`): along any family morphism, which may widen
  relations, satisfaction is *preserved* forward along the induced renaming.
  It is not reflected in general (`Thms.sat_of_hom_not_reflect`).
- **Exact reduct** (`Inst.sat_map_iff`): the institution's satisfaction
  condition is an iff for the reduct. For an exact renaming the source model
  *is* the reduct of the target model (`Thms.ofNamedFamily_eq_reduct`), so
  satisfaction transfers in both directions (`Thms.sat_hom_iff_of_exact`). -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory

variable {α : Type}

/-- Every relation of the family is lawful. -/
def _root_.Silmaril.Formats.Compression.Lossless.NamedFamily.Lawful (F : NamedFamily α) : Prop :=
  ∀ n, (F.ext n).Lawful

/-- Keep each code's relation. -/
def Model.toNamedFamily {A : Sig} (M : Model α A) : NamedFamily α := ⟨A.Name, fun n => (M.code n).rel⟩

/-- A model from a pointwise lawful named family. -/
def Model.ofNamedFamily (F : NamedFamily α) (lawful : F.Lawful) : Model α ⟨F.Names⟩ :=
  ⟨fun n => ⟨F.ext n, lawful n⟩⟩

/-- The signature morphism induced by a family morphism. -/
def _root_.Silmaril.Formats.Compression.Lossless.NamedFamily.Hom.sig {F G : NamedFamily α} (f : NamedFamily.Hom F G) : (⟨F.Names⟩ : Sig) ⟶ ⟨G.Names⟩ :=
  ⟨f.rename⟩

end Silmaril.Formats.Compression.Lossless.Inst
