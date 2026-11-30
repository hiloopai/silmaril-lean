module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Defs
public import Silmaril.Formats.Sqlite.DateTime.WindowsDST.Defs

/-! Adapt an explicit nominal offset provider to SQLite's localtime requests. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST

open Silmaril.Formats.Sqlite.DateTime.WindowsDST

/-- Interpret a localtime request using a selected offset profile. A missing
offset is a supplied localtime failure. Clock requests remain open. -/
def handler (backend : OffsetBackend) : Interaction.Handler Unit
  | (), .localtime _ second =>
    some ((backend ⟨second⟩).map fun offset => BrokenDown.ofUnixSecond (second + offset), ())
  | (), _ => none

end Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST
