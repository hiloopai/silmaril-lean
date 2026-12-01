module

public import Silmaril.Formats.Wadler.Defs
public import Silmaril.Formats.SExp.Printer

/-!
# Concrete S-expression printing policies over the Wadler document algebra

Two total, deterministic `SExp2 α → Doc` layout **policies** that feed the
Wadler-style renderer `Silmaril.Formats.Wadler.Doc.pretty : Nat → Doc → String`
(see `Silmaril.Formats.Wadler.Defs`):

* `compact` — a width-independent one-liner: every list on a single line, atoms
  separated by one space, dotted tails as ` . `. This is the existing general
  printer `SExpPrinter.printSExp2With` rebuilt as a `Doc` (no `line`, no
  `group`), so `pretty w (compact pa e) = printSExp2With pa e` at **every** width
  (`Thms.pretty_compact`).
* `grouped` — a grouped, indented policy: each list is a `Doc.group` whose
  elements are separated by a breakable `Doc.line` and whose continuation lines
  are `Doc.nest`ed two columns past the opening parenthesis. A list is laid out
  flat exactly when its flat width fits the remaining columns (Wadler's local
  fits-test, see the caveats in `Silmaril.Formats.Wadler.Defs`); otherwise its
  elements each start a fresh, indented line. Inner lists re-decide
  independently. The **flattened** form of `grouped` is identical to `compact`
  (`Thms.flat_grouped`), so a `grouped` list that fits renders byte-for-byte as
  the compact printer (`Thms.pretty_grouped_fit`).

## Atom rendering and validity scope

Both policies are generic in the per-atom renderer `printAtom : α → String` and
reproduce the spine of `SExpPrinter.printSExp2With` exactly; they add layout
around atoms but never change how an atom is rendered. The `String`
specializations `compactS`/`groupedS` use `SExpPrinter.quote` (every atom quoted
as a Lisp string literal), so they agree with `SExpPrinter.printSExp2`.

**Roundtrip scope.** The compact output and the *flattened* grouped output equal
`printSExp2`, so they inherit that printer's checked parser contract
(`SExpPrinter.printSExp2?_sound`): where `printSExp2? e` succeeds, parsing
`renderCompact w e` recovers `e` (`Thms.parse_renderCompact`). No roundtrip is
claimed for the **broken** multi-line grouped output: the newlines and
indentation it introduces are outside what these theorems cover.
-/

@[expose] public section

universe u

namespace Silmaril.Formats.SExpPretty

open Silmaril.Formats.Wadler (Doc)

variable {α : Type u}

mutual
/-- **Compact** policy: the one-line rendering of `SExpPrinter.printSExp2With`,
rebuilt as a `Doc` with no breaks. `pretty` on it is width-independent. -/
def compact (printAtom : α → String) : SExp2 α → Doc
  | .nil => .text "()"
  | .atom v => .text (printAtom v)
  | .cons car cdr =>
      .cat (.text "(")
        (.cat (compact printAtom car) (.cat (compactTail printAtom cdr) (.text ")")))
/-- The tail of a compact cons spine: ` ` before each element, ` . ` before a
dotted (atom) tail. -/
def compactTail (printAtom : α → String) : SExp2 α → Doc
  | .nil => .nil
  | .cons car cdr =>
      .cat (.text " ") (.cat (compact printAtom car) (compactTail printAtom cdr))
  | .atom v => .cat (.text " . ") (.text (printAtom v))
end

mutual
/-- **Grouped** policy: each list is a `group`; elements are separated by a
breakable `line`, and continuation lines are `nest`ed two columns in. A list
stays flat iff its flat width fits the remaining columns; otherwise every
element starts on its own indented line. Dotted tails stay on the line. -/
def grouped (printAtom : α → String) : SExp2 α → Doc
  | .nil => .text "()"
  | .atom v => .text (printAtom v)
  | .cons car cdr =>
      .group (.cat (.text "(")
        (.cat (.nest 2 (.cat (grouped printAtom car) (groupedTail printAtom cdr)))
          (.text ")")))
/-- The tail of a grouped cons spine: a breakable `line` before each element,
` . ` before a dotted (atom) tail. -/
def groupedTail (printAtom : α → String) : SExp2 α → Doc
  | .nil => .nil
  | .cons car cdr =>
      .cat .line (.cat (grouped printAtom car) (groupedTail printAtom cdr))
  | .atom v => .cat (.text " . ") (.text (printAtom v))
end

/-- `compact` with every atom quoted (`SExpPrinter.quote`), matching
`SExpPrinter.printSExp2`. -/
def compactS (e : SExp2 String) : Doc := compact SExpPrinter.quote e

/-- `grouped` with every atom quoted (`SExpPrinter.quote`), matching
`SExpPrinter.printSExp2` when flattened. -/
def groupedS (e : SExp2 String) : Doc := grouped SExpPrinter.quote e

/-- Render an S-expression on one line at width `w` (width-independent; equals
`SExpPrinter.printSExp2`, see `Thms.renderCompact_eq`). -/
def renderCompact (w : Nat) (e : SExp2 String) : String := Doc.pretty w (compactS e)

/-- Render an S-expression with the grouped, indented policy at width `w`. -/
def renderGrouped (w : Nat) (e : SExp2 String) : String := Doc.pretty w (groupedS e)

end Silmaril.Formats.SExpPretty
