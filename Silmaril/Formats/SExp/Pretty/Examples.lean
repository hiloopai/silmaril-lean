module

public import Silmaril.Formats.SExp.Pretty.Thms

/-!
# S-expression printing policies: worked examples, checked by the kernel

Exact multi-line / width-boundary layouts of the `grouped` policy and the
width-independence of `compact`, each pinned to its exact text by `decide`
(kernel reduction). Atoms are rendered with the identity `printAtom` for
readability.

The `String` entry points `renderCompact`/`renderGrouped` quote every atom via
`SExpPrinter.quote`; `String.join` inside `quote` does not reduce in the kernel
under the module system, so their exact quoted text is not pinned here. Instead
their agreement with the audited `SExpPrinter.printSExp2` is checked through the
laws (`renderCompact_eq`), which is the stronger statement.
-/

namespace Silmaril.Formats.SExpPretty

open Silmaril.Formats
open Silmaril.Formats.Wadler (Doc)

private def L : List (SExp2 String) → SExp2 String
  | [] => .nil
  | x :: xs => .cons x (L xs)

private def s (n : String) : SExp2 String := .atom n

/-- `(define (square x) (* x x))`, a 27-column one-liner. -/
private def defSquare : SExp2 String :=
  L [s "define", L [s "square", s "x"], L [s "*", s "x", s "x"]]

/-! ## `grouped` at decreasing widths (identity atom renderer) -/

/-- Wide enough: the whole form fits on one line. -/
example : Doc.pretty 27 (grouped id defSquare) = "(define (square x) (* x x))" := by decide

/-- At width 20 the outer list breaks; each inner list still fits flat and is
indented two columns. -/
example : Doc.pretty 20 (grouped id defSquare) =
    "(define\n  (square x)\n  (* x x))" := by decide

/-- At width 10 the `(square x)` sublist no longer fits and breaks in turn,
nesting a further two columns; `(* x x)` (width 7 at column 2) still fits. -/
example : Doc.pretty 10 (grouped id defSquare) =
    "(define\n  (square\n    x)\n  (* x x))" := by decide

/-- A dotted pair stays on the line (its tail is never broken). -/
example : Doc.pretty 3 (grouped id (.cons (s "a") (s "b"))) = "(a . b)" := by decide

/-! ## `compact` is width-independent, and equals the grouped flat form -/

example : Doc.pretty 3 (compact id defSquare) = "(define (square x) (* x x))" := by decide
example : Doc.pretty 1000 (compact id defSquare) = "(define (square x) (* x x))" := by decide

/-- `grouped` at or above the flat width reproduces the compact one-liner. -/
example : Doc.pretty 27 (grouped id defSquare) = Doc.pretty 27 (compact id defSquare) := by decide

/-! ## The `String` entry points agree with the audited printer -/

/-- `renderCompact` is exactly `SExpPrinter.printSExp2`, at every width. -/
example (e : SExp2 String) : renderCompact 5 e = SExpPrinter.printSExp2 e := renderCompact_eq 5 e

/-- …and is therefore width-independent. -/
example (e : SExp2 String) : renderCompact 1 e = renderCompact 999 e := by
  rw [renderCompact_eq, renderCompact_eq]

/-- `renderGrouped` reproduces `printSExp2` exactly when the whole form fits. -/
example (e : SExp2 String) (w : Nat) (h : (SExpPrinter.printSExp2 e).length ≤ w) :
    renderGrouped w e = SExpPrinter.printSExp2 e := renderGrouped_fit e h

end Silmaril.Formats.SExpPretty
