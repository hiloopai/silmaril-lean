module

public import Silmaril.Formats.Dasl.Masl.Tile

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

theorem tile_scalar_invalid : tileManifest (.scalar (.data .null) : Value) = false := by
  rfl

theorem at_tile_scalar_invalid : atTileManifest (.scalar (.data .null) : Value) = false := by
  rfl

end Silmaril.Formats.Dasl.Masl
