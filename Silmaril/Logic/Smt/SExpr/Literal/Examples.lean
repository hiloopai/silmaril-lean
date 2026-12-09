module

public import Silmaril.Logic.Smt.SExpr.Literal.Defs
meta import Silmaril.Logic.Smt.SExpr.Literal.Defs

/-! String literals and symbols stay distinct; malformed literals reject. -/

namespace Silmaril.Logic.Smt.SExpr.Literal.Examples

open Silmaril.Logic.Smt

private meta def read (s : String) : Option (List Datum) := readData s.toUTF8.toList

private meta def shape : Datum → String
  | .symbol s => s!"sym:{s}"
  | .string s => s!"str:{s}"
  | .list xs => "(" ++ " ".intercalate (xs.attach.map fun ⟨x, _⟩ => shape x) ++ ")"

private meta def shapes (s : String) : Option (List String) := (read s).map (·.map shape)

-- The Alethe argument list of a RARE rewrite: a string literal, then a symbol.
#guard shapes "(:args (\"eq-refl\" r2))" = some ["(sym::args (str:eq-refl sym:r2))"]
-- The literal and the symbol of the same spelling differ.
#guard shapes "\"eq-refl\" eq-refl" = some ["str:eq-refl", "sym:eq-refl"]
-- `""` is one quote; parentheses, `;` and spaces inside a literal are content.
#guard shapes "\"a\"\"b\"" = some ["str:a\"b"]
#guard shapes "(\"x (y) ; z\")" = some ["(str:x (y) ; z)"]
#guard shapes "\"\"" = some ["str:"]
#guard shapes "(\"a\");c\n" = some ["(str:a)"]
-- A quote inside a comment is ignored, as before.
#guard shapes "; \"\n(a)" = some ["(sym:a)"]
-- Malformed: unterminated, glued to a symbol on either side, non-ASCII, quoted-symbol bars.
#guard read "\"eq-refl" = none
#guard read "(\"a)" = none
#guard read "ab\"c\"" = none
#guard read "\"c\"ab" = none
#guard (readData [34, 200, 34]) = none
#guard read "|a b|" = none
#guard read "(a" = none

-- Without literals the result is the shared reader's, and only then does it convert to `SE`.
#guard (read "(a (b c) d)").bind (·.mapM Datum.toSE?) = readForms "(a (b c) d)".toUTF8.toList
#guard (read "(a \"b\")").bind (·.mapM Datum.toSE?) = none
#guard readForms "(a \"b\")".toUTF8.toList = none

end Silmaril.Logic.Smt.SExpr.Literal.Examples
