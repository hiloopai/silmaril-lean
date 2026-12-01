module

public import Silmaril.Formats.JsonDemo.Lexer.Defs
import Silmaril.Proofs.Formats.JsonDemo.Lexer.Fusion

public section

namespace Silmaril.Formats.JsonDemo

/-- With the same fuel and cursor, fused skipping equals scanning and then removing whitespace.
The accumulators record prior pieces in reverse order. Equality includes error kinds and offsets. -/
theorem lexLoop_eq_scanLoop_filter (fuel : Nat) (input : Internal.Cursor) (pieces : List Piece) :
    Internal.lexLoop fuel input (pieces.filterMap Piece.toToken) =
      (Internal.scanLoop fuel input pieces).map Scanned.significant :=
  Proofs.Formats.JsonDemo.Lexer.lexLoop_eq_scanLoop_filter fuel input pieces

/-- For every byte list, the public lexer returns the same tokens, offsets and EOF, or the same
error, as scanning both kinds of pieces and then filtering. -/
theorem lex_eq_scan_filter (bytes : List UInt8) :
    lex bytes = (scan bytes).map Scanned.significant :=
  lexLoop_eq_scanLoop_filter (bytes.length + 1) ⟨bytes, 0⟩ []

end Silmaril.Formats.JsonDemo

end
