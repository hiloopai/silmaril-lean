module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Thms
import Silmaril.Proofs.Formats.Feather.V2.MixedCollectionCheckedFixture

/-! The existing spliced LZ4_FRAME/uncompressed fixture through the checked
collection reader. Kernel theorems. -/

public section

namespace Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Examples

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed
open Silmaril.Formats.Feather.V2.Mixed.Fixture

/-- The dispatching reader reads both records, with slots `[some 0, none]`. -/
theorem mixed_readFileWith :
    readFileWith (standardChecked {}) ({} : Limits).observation mixed =
      .ok (expected, [some 0, none]) :=
  Proofs.Formats.Feather.V2.MixedCollectionCheckedFixture.mixed_readFileWith

theorem mixed_checked_wire :
    Nonempty (WholeWireWith (standardRecordCodecs {}) ({} : Limits).observation mixed expected
      [some 0, none]) :=
  readFileWith_sound (standardChecked_sound {}) mixed_readFileWith

end Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Examples
