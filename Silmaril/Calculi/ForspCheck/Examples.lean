module

public import Silmaril.Calculi.ForspCheck.Thms

/-! # Executable Forsp text checks and end-to-end examples -/

@[expose] public section
namespace Silmaril.Calculi.ForspCheck.Examples

open ForspTyped
open ForspSyntax (runFile)
open ForspSyntax.Examples (square stack)

abbrev one := Shape.cons .num .nil
abbrev unary := Ty.fn one one

/-- Project the numerical result of the total denotation on single-number stacks. -/
def number? : (s : Shape) → s.Meaning → Option Int64
  | .cons .num .nil, (n, _) => some n
  | _, _ => none

def answer {text : String} {macros : ForspSyntax.Macros} (c : CheckedFile text macros) :
    Option Int64 :=
  number? c.program.shape c.denote.2

/-- The parser's square example needs the argument shape of its first block. -/
def sq := certificate square [([0], .thunk one)]

example : sq.Safe := sq.safe
example : answer sq = some 36 := by decide +kernel
example : stack (runFile 32 square) = some [.data 36] := rfl

/-- Capture a function argument in a returned closure. The trailing object
is file input and is not checked as a second computation. -/
def twice := "(($f (f f)) $twice (2 *) twice $four 5 four) (unbound)"
def inputs : Hints :=
  [([0], .thunk (.cons unary .nil)), ([0, 1], .thunk one), ([2], .thunk one)]

def four := certificate twice inputs

theorem twice_checked : fileShape twice inputs = .ok one := rfl
theorem twice_safe : four.Safe := four.safe
example : answer four = some 20 := by decide +kernel
example : stack (runFile 60 twice) = some [.data 20] := rfl

/-- Selecting between two thunks with empty input requires no annotations. -/
def choose := "((11) (22) 't cswap $_ $chosen chosen)"
example : fileShape choose = .ok one := rfl
example : answer (certificate choose) = some 22 := by decide +kernel
example : stack (runFile 32 choose) = some [.data 22] := rfl

/-- A closure keeps the older binding when its caller rebinds the name. -/
def shadow := "(40 $x (x) $f 'other $x f)"
example : answer (certificate shadow) = some 40 := by decide +kernel
example : stack (runFile 32 shadow) = some [.data 40] := rfl

/-- Build a pair containing a closure, then recover and call it. -/
def pair := "('(quote) (3 -) cons car $dec 10 dec)"
example : answer (certificate pair [([1], .thunk one)]) = some 7 := by decide +kernel
example : stack (runFile 32 pair) = some [.data 7] := rfl

/-! ## Literal and reader choices -/

example : fileShape "('t '())" = .ok (.cons .bool (.cons .bool .nil)) := rfl
example : fileShape "('t '())" [([0], .literal .atom), ([1], .literal .nil)] =
    .ok (.cons .nil (.cons .atom .nil)) := rfl
example : fileShape "('(t) car)" [([0], .literal (.pair .bool .nil))] =
    .ok (.cons .bool .nil) := rfl
example : fileShape "('(') car)" = .ok (.cons .atom .nil) := rfl
example : fileShape "(2 'x pop 'x push)" [] .quoteOnly = .ok one := rfl
example : fileShape "(2 quote x pop x)" [] .none = .ok one := rfl
example : fileShape "()" = .ok .nil := rfl

/-! ## Rejections and open assumptions -/

-- No fallback to an older binding of a more convenient type.
example : fileShape "((7) $f (2 *) $f f)" [([2], .thunk one)] =
    .error (.callShape [4] "f" one .nil) := rfl
example : fileShape "(1 $x 'wrong $x 6 x *)" =
    .error (.badStack [6] "*" (.cons .atom one)) := rfl
example : fileShape "(1 $push)" = .error (.reservedName [1] "push") := rfl
example : fileShape square = .error (.badStack [0, 0] "pop" .nil) := rfl
example : fileShape "(1 'a 't cswap)" =
    .error (.badStack [3] "cswap" (.cons .bool (.cons .atom one))) := rfl
example : fileShape "(^missing)" = .error (.unknownName [0] "missing") := rfl
example : fileShape "(read)" = .error (.unknownName [0] "read") := rfl
example : fileShape "(('))" = .error (.missingQuote [0, 0]) := rfl
example : fileShape "()" [([0], .thunk one)] = .error (.unusedHint [0]) := rfl
example : fileShape "('a)" [([0], .literal .bool)] = .error (.badLiteral [0]) := rfl
example : fileShape "('a)" [([0], .thunk .nil)] = .error (.badHint [0]) := rfl
example : fileShape "(())" [([0], .thunk .nil), ([0], .thunk .nil)] =
    .error (.unusedHint [0]) := rfl
example : fileShape "(1) (" = .error (.read .unclosedList) := rfl
example : fileShape "" = .error (.read .emptyProgram) := rfl

/-- Raw object checking allows both nonzero source labels and explicit
assumptions unavailable in the closed file checker. -/
def openCall : Forsp.Reference.Value := .pair (.sym "f") .nil 17

example : (checkObject openCall [] [("f", unary)] one).map (·.shape) = .ok one := rfl
example : (checkObject openCall [] [] one).map (·.shape) =
    .error (.unknownName [0] "f") := rfl
example : (checkObject openCall [] [("f", unary)]).map (·.shape) =
    .error (.callShape [0] "f" one .nil) := rfl

example : (checkObject openCall [] [("*", unary)] one).map (·.shape) =
    .error (.reservedName [] "*") := rfl
example : (checkObject (.pair (.data 7) (.data 8))).map (·.shape) =
    .error (.improperCode [1]) := rfl

end Silmaril.Calculi.ForspCheck.Examples
