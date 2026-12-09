module

public import Silmaril.Formats.Feather.V2.Mixed.Defs
public import Silmaril.Formats.Feather.V2.Fixture

@[expose] public section

/-! A two-record Feather V2 file whose record 0 is BUFFER/LZ4_FRAME and whose
record 1 is uncompressed. `scripts/feather-v2-oracle/mixed.py` builds it by
splicing whole PyArrow 26.0.1 `write_feather(..., chunksize=2)` messages,
rewrites only the two footer Block structs, and checks that PyArrow reopens
it as the original table.

Blocks: record 0 at 184 (metadata 224, body 136); record 1 at 544 (metadata
208, body 40). The footer is at 800 with length 232. -/

namespace Silmaril.Formats.Feather.V2.Mixed.Fixture

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

def mixed : KBytes :=
  let raw := V2.Fixture.mixedLz4Uncompressed
  .leaf raw.size (KBytes.leVal raw.data.toList)

def fields : List Field := [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]

def expected : AbstractTable where
  fields := fields
  batches := [
    [[some (.int32 1), some (.utf8 "one")], [none, some (.utf8 "")]],
    [[some (.int32 (-7)), none], [some (.int32 2147483647), some (.utf8 "é")]]]

def blocks : List FileBlock := [⟨184, 224, 136⟩, ⟨544, 208, 40⟩]

/-- The footer span of the fixture is `(800, 232)`. -/
def spanAsExpected : Except Arrow.Error (FooterSpan mixed) → Bool
  | .ok span => span.start == 800 && span.length == 232
  | .error _ => false

def footerAsExpected : Except Arrow.Error FileFooter → Bool
  | .ok footer => decide (footer.blocks = blocks ∧ footer.fields = fields)
  | .error _ => false

def isError {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

def readAsExpected : Except Error (AbstractTable × List BodyCodec) → Bool
  | .ok (table, codecs) => decide (table = expected ∧ codecs = [.lz4Frame, .uncompressed])
  | .error _ => false

end Silmaril.Formats.Feather.V2.Mixed.Fixture
