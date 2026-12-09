module

import Silmaril.Wasm.Wax.Full.Fragment.Literal.Defs
meta import Silmaril.Wasm.Wax.Full.Fragment.Literal.Defs

/-! # Literal-encoding agreement: boundary regression fixtures

Each fixture computes both compilers' encodings of one literal (`fragLit`; `fullLitCore` or
`fullNegWrapCore` after `Lower.negFits`). It checks that they are the same Core code (compared
by `repr`, since Core instructions have no decidable equality). The cases are the width and
sign boundaries of `Literal.Thms`, plus float literals of the `Text.FN` relation.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.Literal.Tests

meta section

open Silmaril.Wasm

def showCode (c : Option (List Wasm.Instr)) : String := toString (repr c)

/-- Both encodings of `s` (or `-s`) at an integer type, by `repr`. -/
def intPair (it : IntType) (s : String) (neg : Bool) : String × String :=
  let frag := (fragLit (.num (.int it)) false s neg {} {}).map (·.1)
  let full : Option (List Wasm.Instr) :=
    if neg then
      if Lower.negFits it.width s then (fullLitCore {} [] (intFull it) ("-" ++ s)).map ([·])
      else fullNegWrapCore {} [] (intFull it) s
    else (fullLitCore {} [] (intFull it) s).map ([·])
  (showCode frag, showCode full)

def intAgrees (it : IntType) (s : String) (neg : Bool) : Bool :=
  let (a, b) := intPair it s neg
  a == b && a != showCode none

/-- Both encodings of a float literal (`neg` prefixes `-`). -/
def floatAgrees (ft : FloatType) (s : String) (neg : Bool) : Bool :=
  let x := if neg then "-" ++ s else s
  let a := showCode ((fragLit (.num (.float ft)) true s neg {} {}).map (·.1))
  let b := showCode ((fullLitCore {} [] (floatFull ft) x).map ([·]))
  a == b && a != showCode none

-- i32: unsigned boundaries, hex, separators.
#guard ["0", "1", "2147483647", "2147483648", "4294967295", "0x7FFF_FFFF", "0xffff_ffff",
  "1_000"].all fun s => intAgrees .i32 s false
-- i32 negation: folded up to 2^31, `0 - n` beyond.
#guard ["0", "1", "2147483647", "2147483648", "0x8000_0000"].all fun s => intAgrees .i32 s true
#guard ["2147483649", "4294967295", "0xFFFF_FFFF"].all fun s =>
  intAgrees .i32 s true && !Lower.negFits 32 s
-- i64 boundaries.
#guard ["0", "4294967296", "9223372036854775807", "9223372036854775808",
  "18446744073709551615", "0xFFFF_FFFF_FFFF_FFFF"].all fun s => intAgrees .i64 s false
#guard ["9223372036854775807", "9223372036854775808"].all fun s => intAgrees .i64 s true
#guard ["9223372036854775809", "18446744073709551615"].all fun s =>
  intAgrees .i64 s true && !Lower.negFits 64 s
-- Out of range at the type: both reject (the fragment fails, the full reader finds no iN).
#guard (fragLit (.num (.int .i32)) false "4294967296" false {} {}).isNone
#guard (fullLitCore {} [] .i32 "4294967296").isNone
-- Floats of the text relation, both widths, both signs; integer texts at float type.
#guard ["1.5", "0.1", "1e10", "0x1.8p3", "0x1p-149", "16", "0x10", "inf", "nan", "nan:0x1",
  "3.4028234663852886e38"].all fun s =>
    floatAgrees .f32 s false && floatAgrees .f32 s true &&
    floatAgrees .f64 s false && floatAgrees .f64 s true

end

end Silmaril.Wasm.Wax.Full.Fragment.Literal.Tests
