module

import Silmaril.Formats.VegaLite.Data.Defs

/-! # VegaLite data layer structural properties -/

namespace Silmaril.Formats.VegaLite.Data

variable {T : Type} in
/-- An empty inline dataset has zero rows. -/
theorem InlineData.rowCount_empty : ({ values := [] } : InlineData T).rowCount = 0 := rfl

variable {T : Type} in
/-- An empty inline dataset has zero arity. -/
theorem InlineData.arity_empty : ({ values := [] } : InlineData T).arity = 0 := rfl

variable {T : Type} in
/-- An empty inline dataset vacuously has consistent arity. -/
theorem InlineData.consistentArity_empty : ({ values := [] } : InlineData T).ConsistentArity := by
  intro _ h; simp at h

/-- A URL data source is not inline. -/
theorem DataSource.url_ne_inline (T : Type) (u : UrlData) (d : InlineData T) :
    DataSource.url u ≠ DataSource.inline (Temporal := T) d := by
  intro h; cases h

/-- Converting a null cell yields `none` for any column kind. -/
theorem convertCell_null (kind : VLColumnKind) (field : String) (idx : Nat) (T : Type) :
    convertCell (Temporal := T) .null kind field idx = .ok none := by
  cases kind <;> rfl

/-- The string cell codec round-trips pure ASCII.
This requires the UTF-8 round-trip property from Prelude. -/
def Task.stringCellCodecRoundtrip : Prop :=
  ∀ (s : String), s.toUTF8.toList.all (· < 128) = true →
    stringCellCodec.parse (stringCellCodec.print s).get! = some s

/-- The boolean cell codec recognizes "true". -/
theorem boolCellCodec_true :
    boolCellCodec.parse [0x74, 0x72, 0x75, 0x65] = some true := by rfl

/-- The boolean cell codec recognizes "false". -/
theorem boolCellCodec_false :
    boolCellCodec.parse [0x66, 0x61, 0x6C, 0x73, 0x65] = some false := by rfl

end Silmaril.Formats.VegaLite.Data
