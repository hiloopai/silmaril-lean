module

public import Silmaril.Semantics.Accept.LinearRegex.Defs
import Silmaril.Proofs.Semantics.Accept.LinearRegex

@[expose] public section

namespace Silmaril.Accept.LinearRegex

variable {α : Type}

/-- The suffix table decides the concatenation language with the specified edges. -/
theorem search_iff (left right : Bool) (pieces : List (Piece α)) (input : List α) :
    search left right pieces input = true ↔ Accepts right (searchPieces left pieces) input :=
  Proofs.Semantics.Accept.LinearRegex.search_iff left right pieces input

/-- Without `^`, any starting position (including after the final symbol) is eligible. -/
theorem unanchored_iff (right : Bool) (pieces : List (Piece α)) (input : List α) :
    search false right pieces input = true ↔
      ∃ skipped tail, input = skipped ++ tail ∧ Accepts right pieces tail :=
  Proofs.Semantics.Accept.LinearRegex.unanchored_iff right pieces input

end Silmaril.Accept.LinearRegex
