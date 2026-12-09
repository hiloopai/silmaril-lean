module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Formats.Feather.V2.Fixture

@[expose] public section

/-! The PyArrow 26.0.1 uncompressed V2 fixture
`tests/formats/feather-v2/flat-uncompressed.feather` and its expected ordered
observation. -/

namespace Silmaril.Formats.Feather.V2.Uncompressed

open Silmaril Silmaril.Formats.Arrow

def feather : KBytes :=
  let raw := V2.Fixture.flatUncompressed
  .leaf raw.size (KBytes.leVal raw.data.toList)

def expectedFields : List Field :=
  [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]

def expectedBatches : List (List Row) :=
  [[
    [some (.int32 1), some (.utf8 "one")],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]
  ]]

def expected : AbstractTable := ⟨expectedFields, expectedBatches⟩

end Silmaril.Formats.Feather.V2.Uncompressed
