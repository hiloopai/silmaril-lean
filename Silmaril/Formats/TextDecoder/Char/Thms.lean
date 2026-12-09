module

public import Silmaril.Formats.TextDecoder.Char.Defs
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Silmaril.Proofs.Formats.TextDecoder.Char

/-!
# Inclusions between character decoder categories

The facts behind the diagram in `Silmaril.Formats.TextDecoder.Char.Defs`:

* `Decoder.post g` is faithful; full and injective on objects when `g` is
  injective.  In particular `totalToPartial = post some` is full and faithful,
  but no morphism leaves a partial decoder that rejects some input towards a
  total decoder (`isEmpty_hom_of_reject`), so it is not essentially surjective.
* `strictToLax` is faithful but not full (`not_full_strictToLax`).
* `extToLax` (fixed domain with the extension order) is faithful but not full
  (`not_full_extToLax`).
* `InjDecoder τ ⥤ Decoder τ` is Mathlib's full subcategory inclusion (full and
  faithful by `ObjectProperty.full_ι`/`faithful_ι`).  Hom-sets into an injective
  decoder have at most one element (`subsingleton_hom`); a morphism exists
  exactly when the value sets are nested (`nonempty_hom_iff`, which holds for
  all decoders), so injective decoders up to isomorphism form the poset of
  their value sets.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

variable {τ τ' β : Type}

instance (g : τ → τ') : (Decoder.post g).Faithful :=
  ⟨fun h => Proofs.Formats.TextDecoder.post_map_injective g h⟩

theorem Decoder.post_full {g : τ → τ'} (hg : Function.Injective g) : (Decoder.post g).Full :=
  ⟨Proofs.Formats.TextDecoder.post_map_surjective hg⟩

theorem Decoder.post_obj_injective {g : τ → τ'} (hg : Function.Injective g) :
    Function.Injective (Decoder.post g).obj :=
  Proofs.Formats.TextDecoder.post_obj_injective hg

instance : totalToPartial.Full := Decoder.post_full (Option.some_injective _)

/-- A partial decoder that rejects an input has no renaming into a total one. -/
theorem isEmpty_hom_of_reject {X : Decoder (Option β)} {a : X.Src} (ha : X.dec a = none)
    (Y : Decoder β) : IsEmpty (X ⟶ (Decoder.post some).obj Y) :=
  Proofs.Formats.TextDecoder.isEmpty_hom_of_reject ha Y

instance : (LaxDecoder.strictToLax β).Faithful :=
  ⟨fun h => Proofs.Formats.TextDecoder.strictToLax_map_injective h⟩

/-- Lax renamings are strictly more than strict ones. -/
theorem not_full_strictToLax (b : β) : ¬ (LaxDecoder.strictToLax β).Full :=
  Proofs.Formats.TextDecoder.not_full_strictToLax b

instance (α : Type) : (LaxDecoder.extToLax α β).Faithful :=
  ⟨fun h => Proofs.Formats.TextDecoder.extToLax_map_injective h⟩

/-- The extension order of a fixed domain misses the non-identity renamings. -/
theorem not_full_extToLax : ¬ (LaxDecoder.extToLax Bool β).Full :=
  Proofs.Formats.TextDecoder.not_full_extToLax

/-- Renamings into an injective decoder are unique. -/
theorem subsingleton_hom {X Y : Decoder τ} (hY : Function.Injective Y.dec) :
    Subsingleton (X ⟶ Y) :=
  Proofs.Formats.TextDecoder.subsingleton_hom hY

/-- Hom-sets of the injective subcategory have at most one element. -/
instance (X Y : InjDecoder τ) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => ObjectProperty.hom_ext _ (@Subsingleton.elim _ (subsingleton_hom Y.2) f.hom g.hom)⟩

/-- Renamings preserve value sets. -/
theorem Decoder.values_mono {X Y : Decoder τ} (f : X ⟶ Y) : X.values ⊆ Y.values :=
  Proofs.Formats.TextDecoder.values_mono f

/-- A renaming exists exactly when the value sets are nested. -/
theorem Decoder.nonempty_hom_iff {X Y : Decoder τ} : Nonempty (X ⟶ Y) ↔ X.values ⊆ Y.values :=
  Proofs.Formats.TextDecoder.nonempty_hom_iff

/-- Renamings out of an injective decoder are injective. -/
theorem Decoder.ren_injective {X Y : Decoder τ} (hX : Function.Injective X.dec) (f : X ⟶ Y) :
    Function.Injective f.ren :=
  Proofs.Formats.TextDecoder.ren_injective hX f

/-- Lax renamings preserve covered values. -/
theorem LaxDecoder.covered_mono {X Y : LaxDecoder β} (f : X ⟶ Y) :
    covered X.toDecoder.dec ⊆ covered Y.toDecoder.dec :=
  Proofs.Formats.TextDecoder.covered_mono_lax f

end Silmaril.Formats.TextDecoder
