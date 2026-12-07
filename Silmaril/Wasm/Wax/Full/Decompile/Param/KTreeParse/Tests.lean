module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Constant trees with direct calls against production render, lex and parse (executable)

`#guard` runs in the interpreter, not the kernel. These checks are evidence, not proofs. The
samples cover both widths, every leaf shape (parameters, `0`, positives, negatives and both
extremes), all fifteen operators including rotations, and direct calls `f_j(a, b)`. Calls appear
as operands of operators, as rotation receivers, as rotation arguments, and inside other calls.
For each sample `c` and each level `p ∈ {0, 2, 13}` they check:
* production `Render.expr 0 p` succeeds on `KTree.wax c`, and production `lex` of the text
  before `;` yields exactly `ktreeKinds p c` then `;`. This links the token model to the actual
  renderer and lexer;
* production `Parse.expr` at level `p` on those tokens consumes exactly `ktreeKinds p c` and
  returns `KTree.wax c` up to locations.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Tests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

def leaves32 : List (KTree .i32) :=
  [.param 0, .param 1, .lit 0, .lit 5, .lit (BitVec.intMin 32), .lit (-1), .lit 2147483647]
def leaves64 : List (KTree .i64) :=
  [.param 0, .lit 3, .lit (BitVec.intMin 64), .lit (-42)]

/-- Leaves, every operator over two leaves, and calls of functions `0` and `1` on two leaves. -/
def depth1 {t : Silmaril.Wasm.IntType} (ls : List (KTree t)) : List (KTree t) :=
  ls ++ ops.flatMap (fun o => ls.flatMap fun a => ls.map fun b => .bin o a b) ++
    [0, 1].flatMap fun j => ls.flatMap fun a => ls.map fun b => .call j a b

/-- Calls nested in operators, rotations and calls, and operators nested in calls. -/
def nested {t : Silmaril.Wasm.IntType} (ls : List (KTree t)) : List (KTree t) :=
  let small := ls.take 4
  let calls := small.flatMap fun a => small.map fun b => KTree.call 0 a b
  let ops3 : List Silmaril.Wasm.IntBinOp := [.sub, .mul, .shl, .rotl, .rotr]
  ops3.flatMap (fun o => calls.flatMap fun c => small.flatMap fun l =>
      [.bin o c l, .bin o l c, .bin o c c]) ++
    calls.flatMap (fun c => small.map fun l => .call 1 c (.bin .add l c)) ++
    ops3.flatMap (fun o => small.flatMap fun a => small.map fun b =>
      .call 2 (.bin o a b) (.bin .mul b a))

def lexToks (s : String) : Option (Array LToken) := (lex s.toUTF8).toOption

def ok {t : Silmaril.Wasm.IntType} (c : KTree t) : Bool :=
  [0, 2, 13].all fun p =>
    match Render.expr 0 p c.wax with
    | .error _ => false
    | .ok s =>
      match lexToks (s ++ ";") with
      | none => false
      | some ts =>
        ts.toList.map (·.tok) == ktreeKinds p c ++ [.semi, .eof] &&
        match (Parse.expr ts 1000 p false).run 0 with
        | .ok ((e, _), j) => j == (ktreeKinds p c).length && relocInstr Loc.dummy e == c.wax
        | .error _ => false

#guard (depth1 leaves32).all ok
#guard (depth1 leaves64).all ok
#guard (nested leaves32).all ok
#guard (nested leaves64).all ok

-- a call is parenthesized only above postfix level
#guard ktreeKinds 14 (KTree.call 0 (.param 0) (.param 1) : KTree .i32) =
  .lparen :: (ktreeKinds 13 (KTree.call 0 (.param 0) (.param 1) : KTree .i32) ++ [.rparen])

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Tests
