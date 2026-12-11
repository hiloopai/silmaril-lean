module

public import Silmaril.Formats.Sqlite.File.Freelist.Paged.Thms
public import Silmaril.Prelude.Recognizer.Thms
import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Thms
import Silmaril.Formats.Sqlite.File.Freelist.Chain.Thms

/-! # Freelist recognizers and projections

The compatibility margin restricts a trunk relation. The existing reader
is complete for such restrictions, but need not enforce them. Membership
projection preserves recognition of the projected relation only.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

open Silmaril.Recognizer

namespace FreelistTrunk

theorem reader_spec (image : Image) (room : 8 ≤ image.header.usableSize) :
    SoundOn (fun _ => True) (At image) (parseFreelistTrunk? image) ∧
    CompleteOn (fun _ => True) (At image) (parseFreelistTrunk? image) :=
  sound_complete_iff.mpr fun n _ t => parseFreelistTrunk?_iff image n t room

/-- Projecting a sized predicate into a general one intersects it with capacity. -/
theorem project_sized (E : Nat → FreelistTrunk → Prop) (usable : Nat) :
    project (fun t : Sized usable => t.val) (fun n t => E n t.val) =
      E ⊓ (fun _ t => Fits usable t) :=
  funext fun n => funext fun t => propext (sized_projection (E n) usable t)

/-- Supplying this profile to the chain preserves order and termination. -/
def legacyProfile (image : Image) : Profile (At image) :=
  ⟨fun n t => At image n t ∧ LegacyUnused image.header.usableSize t, fun _ _ h => h.1⟩

end FreelistTrunk

namespace Freelist

theorem Chain.mono {A B : Nat → FreelistTrunk → Prop} (sub : A ≤ B)
    {first : Nat} {fl : Freelist} (h : Chain A first fl) : Chain B first fl := by
  induction h with
  | done => exact .done
  | link pos ht _ ih => exact .link pos (sub _ _ ht) ih

/-- The same final count and uniqueness obligations survive weakening a local
profile. This inclusion can be passed directly to `Recognizer.Profile.cast`. -/
theorem valid_mono {A B : Nat → FreelistTrunk → Prop} (sub : A ≤ B) (first count : Nat) :
    Valid A first count ≤ Valid B first count :=
  fun _ h => ⟨h.1.mono sub, h.2⟩

def admitted (image : Image) : Prop := parse? image.source = some image

def observed (image : Image) (fl : Freelist) : Prop :=
  OnPages image.header image.pageCount image.pageRead fl

theorem reader_spec : SoundOn admitted observed freelist? ∧ CompleteOn admitted observed freelist? :=
  sound_complete_iff.mpr fun _ h fl => freelist?_onPages h fl

/-- The compatibility margin is sufficient on admitted images. It is not a reader guard. -/
theorem complete_legacy :
    CompleteOn admitted (fun image => Valid (FreelistTrunk.legacyProfile image).val
      image.header.freelistTrunk image.header.freelistCount) freelist? := by
  intro image fl parsed valid
  exact (freelist?_iff_of_parse? _ _ _ parsed).mpr
    (valid_mono (FreelistTrunk.legacyProfile image).property _ _ fl valid)

theorem members_spec :
    SoundOn admitted (project members observed) (fun image => (freelist? image).map members) ∧
    CompleteOn admitted (project members observed) (fun image => (freelist? image).map members) :=
  ⟨reader_spec.1.project members, reader_spec.2.project members⟩

end Freelist
end Silmaril.Formats.Sqlite.File
