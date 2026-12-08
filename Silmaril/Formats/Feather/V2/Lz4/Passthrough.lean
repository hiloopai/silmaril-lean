module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Fixture

@[expose] public section

/-! The arrow-rs 60.2.0 BUFFER/LZ4_FRAME fixture
`tests/formats/feather-v2/flat-lz4-passthrough.feather`, written by
`scripts/feather-v2-oracle/arrow-rs-writer`. arrow-rs stores a buffer behind
the signed length word `-1` when its LZ4 frame would be larger. In this file,
descriptors 0–3 use `-1`, and descriptor 4, the `text` data, is a compressed
LZ4 frame declaring 122 bytes.

Absolute offsets: record block at 184 (metadata 216, body 128), so the body
is at 400. Descriptors relative to the body: `⟨0, 9⟩`, `⟨16, 24⟩`, `⟨40, 9⟩`,
`⟨56, 28⟩`, `⟨88, 37⟩`. The footer is at 536 with length 216. -/

namespace Silmaril.Formats.Feather.V2.Lz4.Passthrough

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

def feather : KBytes :=
  let raw := V2.Fixture.flatLz4Passthrough
  .leaf raw.size (KBytes.leVal raw.data.toList)

def fields : List Field := [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]

def expected : AbstractTable where
  fields := fields
  batches := [[
    [some (.int32 1), some (.utf8 ("oneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneone" ++
      "oneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneoneone"))],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]]]

def block : FileBlock := ⟨184, 216, 128⟩

def wires : List Buffer := [⟨0, 9⟩, ⟨16, 24⟩, ⟨40, 9⟩, ⟨56, 28⟩, ⟨88, 37⟩]

def metadata : BodyCompression.Metadata := ⟨⟨4, [⟨4, 1⟩, ⟨4, 1⟩], wires⟩, 128⟩

/-- The length-word interpretation of each descriptor, in physical order. -/
def prefixes : List BodyCompression.LengthPrefix :=
  [.literal, .literal, .literal, .literal, .compressed 122]

def readAsExpected : Except Error AbstractTable → Bool
  | .ok table => decide (table = expected)
  | .error _ => false

def spanAsExpected : Except Arrow.Error (FooterSpan feather) → Bool
  | .ok span => span.start == 536 && span.length == 216
  | .error _ => false

def footerAsExpected : Except Arrow.Error FileFooter → Bool
  | .ok footer => decide (footer.blocks = [block] ∧ footer.fields = fields)
  | .error _ => false

def metadataAsExpected :
    Except BodyCompression.MetadataError BodyCompression.Metadata → Bool
  | .ok found => decide (found = metadata)
  | .error _ => false

end Silmaril.Formats.Feather.V2.Lz4.Passthrough
