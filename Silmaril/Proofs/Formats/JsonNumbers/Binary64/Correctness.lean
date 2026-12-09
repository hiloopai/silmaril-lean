module

public import Silmaril.Formats.JsonNumbers.Binary64.Defs
public import Silmaril.Formats.JsonNumbers.Token.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonNumbers.Binary64

open Silmaril.Formats.JsonNumbers
open Silmaril.Numeric.Ieee754.RationalRounding

private theorem leadingMinus_render (t : Token) : (t.render.head? == some 0x2D) = t.negative := by
  cases negative : t.negative with
  | true => simp [Token.render, negative]
  | false =>
    cases integer : t.integer.val with
    | nil =>
      have checked := t.integer.property
      simp [integer, Token.integerB, Token.digitsB] at checked
    | cons digit rest =>
      have notMinus : digit ≠ 0x2D := by
        rintro rfl
        have checked := t.integer.property
        rw [integer] at checked
        change (false && rest.all isDigit) = true at checked
        contradiction
      simp [Token.render, negative, Token.renderUnsigned, integer, notMinus]

theorem parseBinary64?_of_mem_rfc {bs : List UInt8} (valid : bs ∈ rfc) :
    parseBinary64? bs = some (roundSigned (bs.head? == some 0x2D) |value bs|) := by
  obtain ⟨t, parsed⟩ := Option.isSome_iff_exists.mp (Token.parse_isSome_iff.mpr valid)
  have sign := leadingMinus_render t
  rw [Token.render_parse parsed] at sign
  simp only [parseBinary64?, parsed, Option.map_some, Token.roundBinary64, ← sign,
    Token.denote_parse parsed]

end Silmaril.Proofs.Formats.JsonNumbers.Binary64

end
