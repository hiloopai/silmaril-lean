module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Collection.Thms
import Silmaril.Formats.Feather.V2.Mixed.Examples
import Silmaril.Proofs.Formats.Feather.V2.MixedCollectionFixture

/-! The existing spliced LZ4_FRAME/uncompressed fixture (`Mixed.Fixture`)
through the collection API. Record 0 is LZ4_FRAME and record 1 is
uncompressed. All statements are kernel theorems. -/

public section

namespace Silmaril.Formats.Feather.V2.Mixed.Collection.Examples

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Feather.V2.Mixed.Fixture

/-- Over the default collection the fixture has slots `[some 0, none]`. -/
theorem mixed_collection :
    Nonempty (WholeWireWith (standardRecordCodecs {}) ({} : Limits).observation mixed expected
      [some 0, none]) :=
  Proofs.Formats.Feather.V2.MixedCollectionFixture.mixed_collection

theorem mixed_relCollection :
    RelCollection true (standardRecordCodecs {}) ({} : Limits).observation mixed expected :=
  rel_iff.1 Examples.mixed_rel

/-- The LZ4_FRAME record codec alone admits the fixture. -/
theorem lz4_only_admits :
    RelCollection true [lz4Record {}] ({} : Limits).observation mixed expected :=
  relWith_iff.1 Examples.noZstd_admits

/-- The ZSTD record codec alone excludes it, whatever the table. -/
theorem zstd_only_excludes (table : AbstractTable) :
    ¬ RelCollection true [zstdRecord ({} : Limits).zstdBatch] ({} : Limits).observation mixed
      table :=
  Proofs.Formats.Feather.V2.MixedCollectionFixture.zstd_only_excludes table

/-- Denying uncompressed records excludes it, whatever the table. -/
theorem plain_denied_excludes (table : AbstractTable) :
    ¬ RelCollection false (standardRecordCodecs {}) ({} : Limits).observation mixed table :=
  fun rel => Examples.denying_uncompressed_excludes (allowed := fun codec => codec != .uncompressed)
    rfl table (relWith_iff.2 rel)

end Silmaril.Formats.Feather.V2.Mixed.Collection.Examples
