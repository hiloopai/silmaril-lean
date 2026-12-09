module

public import Silmaril.Formats.Compression.Snappy.Wire.Defs
import Silmaril.Formats.Compression.Snappy.Thms
import Silmaril.Proofs.Formats.Compression.Snappy.Wire

/-! The existing raw Snappy reader is sound for the independent grammar and
denotation. Completeness (every grammatical block within the budget decodes)
is not stated here. -/

public section

namespace Silmaril.Formats.Compression.Snappy.Wire

/-- A stored block's output has exactly the length its preamble declares. -/
theorem decodes_length {stored out : List UInt8} (decodes : Decodes stored out) :
    ∃ block, Block.Wire stored block ∧ out.length = block.length := by
  obtain ⟨block, wire, denotes⟩ := decodes
  exact ⟨block, wire, by simp [Snappy.denotes_length denotes, wire.choose_spec.choose_spec.2.2.2]⟩

/-- Every block the reader parses with no unread suffix satisfies the grammar,
within the reader's output budget. -/
theorem parseMember_wire {limit : Nat} {input : List UInt8} {block : Block}
    (parsed : parseMember limit input = .ok (block, [])) :
    Block.Wire input block ∧ block.length ≤ limit :=
  Proofs.Formats.Compression.Snappy.Wire.parseMember_wire parsed

/-- Soundness of the strict reader: its output is the grammar's denotation of
the whole stored block, within the budget. -/
theorem decode_decodes {limit : Nat} {input out : List UInt8} (decoded : decode limit input = .ok out) :
    Decodes input out ∧ out.length ≤ limit :=
  Proofs.Formats.Compression.Snappy.Wire.decode_decodes decoded

end Silmaril.Formats.Compression.Snappy.Wire
