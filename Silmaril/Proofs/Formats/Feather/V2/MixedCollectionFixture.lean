module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Collection.Thms
import Silmaril.Formats.Feather.V2.Mixed.Examples

public section

namespace Silmaril.Proofs.Formats.Feather.V2.MixedCollectionFixture

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Feather.V2.Mixed.Fixture

theorem mixed_collection :
    Nonempty (WholeWireWith (standardRecordCodecs {}) ({} : Limits).observation mixed expected
      [some 0, none]) :=
  wholeWire_iff.1 Examples.mixed_wire

/-- A collection with only the ZSTD record codec excludes the fixture: its
first record names LZ4_FRAME. -/
theorem zstd_only_excludes (table : AbstractTable) :
    ¬ RelCollection true [zstdRecord ({} : Limits).zstdBatch] ({} : Limits).observation mixed
      table := by
  rintro ⟨slots, ⟨w⟩, -⟩
  obtain ⟨w₀⟩ := mixed_collection
  obtain ⟨block, rows, member, wire⟩ := RecordsWireWith.head w₀.records
  obtain ⟨size, envelope, names⟩ := blockWireWith_slot (standard_named {}) wire
  have named : ∀ record ∈ [zstdRecord ({} : Limits).zstdBatch],
      record.Named ({} : Limits).observation.ipc := by
    intro record member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    exact zstdRecord_named _
  exact wholeWireWith_unsupported named w (footer_eq w₀ w ▸ member) envelope names rfl

end Silmaril.Proofs.Formats.Feather.V2.MixedCollectionFixture
