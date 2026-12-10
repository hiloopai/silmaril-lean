module

public import Silmaril.Calculi.ForspSyntax.Eval

/-!
# Forsp text examples

The assertions below reduce the reader and the core evaluator in the kernel.
`stack` returns a value only on completion, with the top item first.
-/

@[expose] public section

namespace Silmaril.Calculi.ForspSyntax.Examples

open Forsp

variable {S D P W : Type}

def stack : Except ReadError (ListResult S D P W) → Option (List (Obj S D P))
  | .ok (.done st) => some st.stack
  | _ => none

def fault : Except ReadError (ListResult S D P W) → Option (Fault S)
  | .ok (.error e _) => some e
  | _ => none

def output : Except ReadError FileResult → Option (List Reference.Value)
  | .ok (.done st) => some st.world.output
  | _ => none

/-! ## Lexing and recognition -/

example : lex {} "a$x^y'; )\nz" =
    .ok [.leaf (.scalar .plain "a"), .leaf (.scalar .pop "x"),
      .leaf (.scalar .push "y"), .leaf .tick, .leaf (.scalar .plain "z")] := rfl

example : lex {} "^ ($)" =
    .ok [.leaf (.scalar .push ""), .left, .leaf (.scalar .pop ""), .right] := rfl

example : lex { macros := .quoteOnly } "'^x$y" =
    .ok [.leaf .tick, .leaf (.scalar .plain "^x$y")] := rfl

example : lex {} "a\rb\x00$x" = .ok [.leaf (.scalar .plain "a\rb")] := rfl
example : parse {} "(()" = .error .unclosedList := rfl
example : parse {} "())" = .error .unexpectedClose := rfl
example : parse { strings := true } "(\"abc)" = .error .unclosedString := rfl
example : runFile 4 "; no program" = .error .emptyProgram := rfl
example : fault (runFile 4 "name") = some .improperCode := rfl

example : stack (runFile 12 "(0 -37 +55z '00 '-0 '0x10)") =
    some [.sym "0x10", .sym "-0", .sym "00", .data 55, .data (-37), .data 0] := rfl
example : Number.whole "-9223372036854775808" = some Int64.minValue := rfl
example : Number.reference "9223372036854775808" = none := rfl

example : quoteOnlyText? "($)" = none := rfl
example : quoteOnlyText? "($x)" = some "( ' x pop ) " := rfl

/-! ## A file is a stream of objects -/

example : output (runFile 20 "(read print read print read print) $x") =
    some [.sym "quote", .sym "x", .sym "pop"] := rfl
example : fault (runFile 5 "(read)") = some (.primitive "end of input") := rfl
example : stack (runFile 12 "(read read eq) (x) (x)") = some [.nil] := rfl

/-! ## Quote consumes exactly one expanded sibling -/

example : stack (runFile 8 "('' 1)") = some [.data 1, .sym "quote"] := rfl
example : fault (runFile 8 "('$x)") = some (.unbound "x") := rfl
example : fault (runFile 8 "(')") = some .missingQuote := rfl
example : stack (runFile 8 "('(') car)") = some [.sym "quote"] := rfl
example : stack (runFile 8 "((') tag)") = some [.data 4] := rfl
example : fault (runFile 12 "((') $f f)") = some .missingQuote := rfl
example : stack (runFile 12 "('(($x)) car cdr cdr car)") = some [.sym "pop"] := rfl
example : stack (runFile 12 "('(x) '(x) eq)") = some [.nil] := rfl
example : stack (runFile 20 "(('(x)) $f f f eq)") = some [.sym "t"] := rfl

/-! ## Closures, lookup and rebinding -/

def square : String := "(($x ^x ^x *) $sq 6 sq)"

theorem square_result : stack (runFile 32 square) = some [.data 36] := rfl

example : stack (runFile 32 "(('x pop 'x push 'x push *) 'sq pop 6 sq)" .quoteOnly) =
    some [.data 36] := rfl
example : stack (runFile 32 "(40 $x (x) $f 1 $x f)") = some [.data 40] := rfl
example : stack (runFile 20 "((3) $f ^f tag f)") = some [.data 3, .data 4] := rfl
example : stack (runFile 12 "(9 $pop 4 $x)") = some [.data 9, .sym "x", .data 4] := rfl
example : stack (runFile 12 "(9 $push ^missing)") = some [.data 9, .sym "missing"] := rfl
example : stack (runFile 12 "(9 $quote ^quote quote missing)") =
    some [.sym "missing", .data 9] := rfl
example : stack (runFile 12 "(9 $ ^)") = some [.data 9] := rfl
example : fault (runFile 8 "($x)") = some .underflow := rfl
example : fault (runFile 8 "(7 $12)") = some .expectedSymbol := rfl

/-! ## Alternative alphabets -/

def shadow : String := "(1 $quote quote)"

theorem shadow_primitive : stack (runTyped .primitive 10 shadow) = some [.data (.number 1)] := rfl
theorem shadow_symbol : fault (runTyped .symbol 10 shadow) = some .missingQuote := rfl

example : stack (runTyped .primitive 12 "('quote '' \"quote\" \"a;$ b\" 12)") =
    some [.data (.number 12), .data (.string "a;$ b"), .data (.string "quote"),
      .sym .quote, .sym (.word "quote")] := rfl

example : stack (runFile 6 "('12 12)") = some [.data 12, .data 12] := rfl
example : stack (Forth.runNumbers 6 "('12 12)") = some [.data 12, .sym "12"] := rfl
example : stack (Forth.runNumbers 12 "(7 $12 12)") = some [.data 7] := rfl
example : fault (Forth.runNumbers 6 "(12z)") = some (.unbound "12z") := rfl
example : fault (Forth.runNumbers 6 "(^12)") = some (.unbound "12") := rfl
example : stack (Forth.runStrings 12 "(007 $12 12)") = some [.sym "007"] := rfl
example : stack (Forth.runNumbers 24 "((12) $f 9 $12 f 12)") = some [.data 9, .data 12] := rfl

/-! ## Programs certified by the core

These are the textual counterparts of the core examples from Bonkoski's
[Forsp article](https://xorvoid.com/forsp.html). See `Thms` for their behavior.
-/

def factorialFive : String := "(
  ($x x) $force
  (force cswap $_ force) $if
  ($f $t $c $fn ^f ^t ^c fn) $endif
  ($f ($x (^x x) f) ($x (^x x) f) force) $Y
  ($g (^g Y)) $rec
  ($self $n ^if (^n 0 eq) 1 (^n 1 - self ^n *) endif) rec $factorial
  5 factorial print
)"

def omega : String := "(($x ^x x) $w ^w w)"

end Silmaril.Calculi.ForspSyntax.Examples
