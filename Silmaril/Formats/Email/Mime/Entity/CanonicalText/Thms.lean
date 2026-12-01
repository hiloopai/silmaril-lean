module

public import Silmaril.Formats.Email.Mime.Entity.CanonicalText.Defs
import Silmaril.Proofs.Formats.Email.Mime.Entity.CanonicalText

@[expose] public section

namespace Silmaril.Formats.Email.Mime.Entity.CanonicalText

theorem check_iff {q m p} : check q m p = true ↔ Represents q m p :=
  Proofs.Formats.Email.Mime.Entity.CanonicalText.check_exact

/-- When the charset resolves to US-ASCII (including the text/plain default),
the witness exposes the repertoire of every octet independently of transfer. -/
theorem usAscii_iff {q m p} (h : charset? q m = some "us-ascii") :
    Represents q m p ↔ LineBreaks p ∧ ∀ b ∈ p, AsciiOctet q m b := by
  simp [Represents, h, Repertoire]

/-- The canonical leaf check preserves and reflects the ordinary recursive
leaf with the same wire, disposition and decoded bytes, refined by §4.1. -/
theorem decodeLeaf?_iff {M : Type} {q : Profile} {r : Reader M} {ctx h w use p} :
    decodeLeaf? q r ctx h w = some (use, p) ↔
    Body r ctx h w (.leaf use p) ∧ Represents q (effectiveType ctx h) p :=
  Proofs.Formats.Email.Mime.Entity.CanonicalText.decode_leaf_exact

end Silmaril.Formats.Email.Mime.Entity.CanonicalText
