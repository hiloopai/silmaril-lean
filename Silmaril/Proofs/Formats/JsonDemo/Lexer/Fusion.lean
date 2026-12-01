module

public import Silmaril.Formats.JsonDemo.Lexer.Defs

public section

namespace Silmaril.Proofs.Formats.JsonDemo.Lexer

open Silmaril.Formats.JsonDemo Silmaril.Formats.JsonDemo.Internal

theorem lexLoop_eq_scanLoop_filter (fuel : Nat) (input : Cursor) (pieces : List Piece) :
    lexLoop fuel input (pieces.filterMap Piece.toToken) =
      (scanLoop fuel input pieces).map Scanned.significant := by
  induction fuel generalizing input pieces with
  | zero => rfl
  | succ fuel ih =>
    cases next : input.bytes.head? with
    | none =>
      simp [lexLoop, scanLoop, next, pure, Except.pure, Except.map, Scanned.significant,
        List.filterMap_reverse]
    | some b =>
      simp only [lexLoop, scanLoop, next]
      split
      · simpa only [List.filterMap_cons, Piece.toToken] using
          ih (input.advance 1) (.whitespace b input.offset :: pieces)
      · cases readLexeme fuel b input with
        | error error => simp [bind, Except.bind, Except.map]
        | ok result =>
          obtain ⟨kind, rest⟩ := result
          simpa [bind, Except.bind, Piece.toToken] using
            ih rest (.significant ⟨kind, input.offset⟩ :: pieces)

end Silmaril.Proofs.Formats.JsonDemo.Lexer

end
