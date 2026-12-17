module

public import Silmaril.Formats.Parquet.WholeFile.OrderedFlat.Defs

/-! Pure structural laws for the ordered-flat table abstraction. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.OrderedFlat

theorem flatten_nil (schema : Schema) : flatten ([] : List (Group schema)) = [] :=
  rfl

end Silmaril.Formats.Parquet.WholeFile.OrderedFlat
