module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Tuple items in the full Wax pipeline

In Wax v0.3.0 (`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`),
`src/lib-wax/parser.mly` distinguishes grouping from a comma list.
`src/lib-wax/typing.ml` applies `expression_type` to each item of that list.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline.TupleOperandTests

meta section

private def arityError {α : Type} : Except Error α → Bool
  | .error (.typing msg) => msg.endsWith "expected one value"
  | _ => false

private def rejects (src : String) : Bool :=
  arityError (compile {} src.toUTF8) &&
  arityError (compileWat {} .wax src.toUTF8) &&
  arityError (compileWat {} .plain src.toUTF8)

private def accepts (src : String) : Bool :=
  (compile {} src.toUTF8).isOk &&
  (compileWat {} .wax src.toUTF8).isOk &&
  (compileWat {} .plain src.toUTF8).isOk

-- A void item must fail during typing, before shadowing can produce invalid WAT.
#guard rejects "fn f() -> i32 { return (dispatch 0 [ else 'a ] { 'a: {} }, 1); }"
#guard rejects
  "fn f(x: i32) -> i32 { return (dispatch 0 [ else 'a ] { 'a: { let x: i64 = 7; } }, x + 1); }"
#guard rejects ("fn f(r: &?any, x: i32) -> i32 { " ++
  "return (match r { null => { return x; } _ => { let x: i64 = 7; } }, x + 1); }")
#guard rejects "fn v() {} fn f() -> i32 { let x: i32 = (1, v()); x; }"
#guard rejects "fn f(k: i32) -> i64 { 'l: do i64 { br_if 'l (1, do {}, k); } }"

-- Grouping preserves the operand's arity. A comma requires one cell from each item,
-- even when flattening a pair and a void call would give the requested total of two.
#guard accepts "fn v() {} fn f() { return (v()); }"
#guard rejects "fn v() {} fn f() { return (v(),); }"

private def pair := "fn pair() -> (i32, i64) { return (1, 2); } "

#guard rejects (pair ++ "fn v() {} fn f() -> (i32, i64) { return (pair(), v()); }")
#guard rejects (pair ++ "fn f() -> (i32, i64) { return (pair(),); }")
#guard accepts (pair ++ "fn f() -> (i32, i64) { return (pair()); }")
#guard accepts (pair ++ "fn f() -> (i32, i64) { let (x, y) = pair(); return (x, y); }")
#guard rejects "fn f() -> (i32, i64, i32) { return ((1, 2), 3); }"
#guard accepts
  "fn f() -> (i32, i64) { return (do { dispatch 0 [ else 'a ] { 'a: {} } 1; }, 2); }"

-- The outer result types still constrain the two literals (wax -f wat --unfold --desugar).
private def nested := "fn f() -> (i32, i64) { return ((1,), (2,)); }"

#guard accepts nested
#guard (compileWat {} .plain nested.toUTF8).toOption == some
  "(func $f (result i32 i64)\n  i32.const 1\n  i64.const 2\n  return\n)\n"

-- An unreachable stack can supply a hole. A diverging block has its own result arity.
#guard accepts "fn f() -> (i64, i32) { unreachable; return (_, 1); }"
#guard accepts "fn f() -> (i64, i32) { return (do i64 { unreachable; }, 1); }"
#guard rejects "fn f() -> i32 { return (do { unreachable; }, 1); }"
#guard rejects "fn v() {} fn f() -> i32 { unreachable; return (v(), 1); }"

end

end Silmaril.Wasm.Wax.Full.Pipeline.TupleOperandTests
