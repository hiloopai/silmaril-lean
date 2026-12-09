module

public import Silmaril.Formats.Feather.V2.Wide.Defs
public import Silmaril.Formats.Feather.V2.Mixed.Fixture
import Silmaril.Formats.Feather.V2.Wide.Thms
import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Examples

/-! The spliced LZ4_FRAME/uncompressed fixture through the widened
codec-parametric reader. Kernel theorems. -/

public section

namespace Silmaril.Formats.Feather.V2.Wide.Examples

open Silmaril Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Mixed.Fixture

theorem mixed_readFileWith :
    readFileWith (Mixed.standardChecked {}) ({} : Mixed.Limits).observation mixed =
      .ok (widen expected, [some 0, none]) :=
  readFileWith_eq.2 ⟨expected, Mixed.Collection.Checked.Examples.mixed_readFileWith, rfl⟩

theorem mixed_narrow : narrow? (widen expected) = some expected := narrow?_widen expected

end Silmaril.Formats.Feather.V2.Wide.Examples
