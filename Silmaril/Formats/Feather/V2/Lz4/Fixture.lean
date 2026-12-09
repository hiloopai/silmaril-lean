module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Fixture

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=2, compression="lz4")`
fixture `tests/formats/feather-v2/flat-lz4.feather`, its expected table, and a
one-byte mutation helper. -/

namespace Silmaril.Formats.Feather.V2.Lz4.Fixture

open Silmaril Silmaril.Formats.Arrow

def feather : KBytes :=
  let raw := V2.Fixture.flatLz4
  .leaf raw.size (KBytes.leVal raw.data.toList)

def patch (bytes : KBytes) (offset width value : Nat) : KBytes :=
  bytes.slice 0 offset ++ .leaf width value ++
    bytes.slice (offset + width) (bytes.len - (offset + width))

/-- The same ordered table as the uncompressed V2 fixture. -/
def expected : AbstractTable where
  fields := [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]
  batches := [[
    [some (.int32 1), some (.utf8 "one")],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]]]

/-- The `text` data buffer with the first byte of its LZ4 frame magic
(file offset 544) set to zero. -/
def corruptMagic : KBytes := patch feather 544 1 0

/-- A frame failure in the codec layer at descriptor 4 of record 0. -/
def codecRejectsTextData : Except Error AbstractTable → Bool
  | .error (.record 0 (.codec (.descriptor 4 (.frame _)))) => true
  | _ => false

end Silmaril.Formats.Feather.V2.Lz4.Fixture
