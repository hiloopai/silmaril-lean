module

import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Render → parse readback on decompiler output

For each module below, the decompiler's AST `a` is rendered, the text is read back with
the full parser (`Full.parseString`), and the result must equal `a` up to source locations:
both sides are compared with `==` after `relocModule ⟨0, 0⟩` (the executable form of
`SameUpToLoc`). The modules exercise representative slice-1 constructs: parenthesization,
statement shapes, literals, holes, branch tuples and block types.

These are executable regression checks on these eight modules, not a theorem about all ASTs
the decompiler produces, and they are not an inventory of every slice-1 construct. They also
say nothing about elaboration, lowering or recompilation of the parsed text. -/

namespace Silmaril.Wasm.Wax.Full.Render.Tests

meta section

open Silmaril.Wasm

def i32 : Wasm.ValType := .num (.int .i32)
def i64 : Wasm.ValType := .num (.int .i64)
def f32 : Wasm.ValType := .num (.float .f32)
def f64 : Wasm.ValType := .num (.float .f64)

def ty (ps rs : List Wasm.ValType) : Wasm.RecType := ⟨[⟨true, [], .func ⟨ps, rs⟩⟩]⟩

def oneFunc (params results : List Wasm.ValType) (body : Wasm.Expr)
    (locals : List Wasm.ValType := []) : Wasm.Module :=
  { types := [ty params results]
    funcs := [Wasm.Func.mk ⟨⟨0, by decide⟩⟩ locals body]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- `ok` when rendering then parsing gives back the decompiled AST up to locations. -/
def readback (m : Wasm.Module) : String :=
  match Decompile.Convert.decompile m with
  | .error _ => "decompile rejected"
  | .ok a => match render a with
    | .error e => s!"render: {e}"
    | .ok s => match Full.parseString s with
      | .error e => s!"parse at {e.loc.start}: {e.message}"
      | .ok b => if relocModule ⟨0, 0⟩ a == relocModule ⟨0, 0⟩ b then "ok" else "differs"

def g (x : Fin (2 ^ 32)) : Wasm.Instr := .localGet ⟨x⟩
def c32 (v : Int) : Wasm.Instr := .intConst .i32 (BitVec.ofInt 32 v)
def l (x : Fin (2 ^ 32)) : Wasm.LabelIdx := ⟨x⟩

-- Precedence: left and right nesting, comparisons, shifts, bitwise, unary and methods.
#guard readback (oneFunc [i32, i32] [i32] [g 0, g 1, .intBinOp .i32 .add, g 0, g 1,
  .intBinOp .i32 .mul, .intBinOp .i32 .sub, g 1, .intBinOp .i32 (.shl), g 0, g 1,
  .intBinOp .i32 .and, .intBinOp .i32 .or, g 0, .intRelOp .i32 (.lt .signed),
  .intTestOp .i32 .eqz, g 1, .intBinOp .i32 .rotl, .intUnOp .i32 .clz]) == "ok"
-- Literals: negative, i64 and f32 ascriptions, NaN payloads, infinities, negative zero.
#guard readback (oneFunc [] [f64] [c32 (-5), .drop, .intConst .i64 (BitVec.ofInt 64 (-1)),
  .drop, .floatConst .f32 0x7FC00001#32, .drop, .floatConst .f64 0xFFF0000000000000#64,
  .drop, .floatConst .f64 0x8000000000000000#64]) == "ok"
-- Fusion hazards split into statements read back through holes; `extend32_s`.
#guard readback (oneFunc [i64] [i64] [g 0, .convert .wrap, .convert (.extend .signed),
  .intUnOp .i64 (.extend .i32), .floatConst .f32 0x3FC00000#32, .floatUnOp .f32 .neg,
  .drop]) == "ok"
-- Locals, tee, `select`, statements between operands and consumers.
#guard readback (oneFunc [i32] [i32] [g 0, .localTee ⟨⟨1, by decide⟩⟩, .nop, g 0, g 0, g 0,
  .select none, .intBinOp .i32 .add] [i32]) == "ok"
-- Blocks, loops, labels, `if`/`else`, branches with values, `br_table`, `return`.
#guard readback (oneFunc [i32] [i32] [
  .block .empty [.loop .empty [g 0, .brIf (l 1), .br (l 0)]],
  .block (.value i32) [c32 7, g 0, .brIf (l 0), .drop, c32 9],
  .block .empty [g 0, .brTable [l 0] (l 0)],
  .drop, g 0, .if_ (.value i32) [c32 1] [g 0, .return_]]) == "ok"
-- A block used as the left operand of an expression statement is parenthesized.
#guard readback (oneFunc [] [i32] [.block (.value i32) [c32 1], c32 2, .intBinOp .i32 .add])
  == "ok"
/-- Multi-value results, branch tuples, block parameters, dead code. -/
def multi : Wasm.Module where
  types := [ty [] [i32, i64], ty [i32] [i32]]
  funcs := [Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [c32 1, .intConst .i64 2, .return_],
    Wasm.Func.mk ⟨⟨1, by decide⟩⟩ [] [g 0, .block (.typeIdx ⟨⟨1, by decide⟩⟩)
      [c32 1, .intBinOp .i32 .add], .return_, .intBinOp .i32 .add, .unreachable]]

/-- Imports, globals, exports and the start function. -/
def fields : Wasm.Module where
  types := [ty [] [], ty [i32] [i32]]
  imports := [⟨"env", "log", .func ⟨⟨1, by decide⟩⟩⟩, ⟨"env", "base", .global ⟨.const, i32⟩⟩]
  globals := [⟨⟨.var, i64⟩, [.intConst .i64 (BitVec.ofInt 64 (-3))]⟩]
  funcs := [Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [c32 0, .call ⟨⟨0, by decide⟩⟩, .drop]]
  exports := [⟨"log", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"g", .global ⟨⟨1, by decide⟩⟩⟩,
    ⟨"main", .func ⟨⟨1, by decide⟩⟩⟩]
  start := some ⟨⟨1, by decide⟩⟩

#guard readback multi == "ok"
#guard readback fields == "ok"

end

end Silmaril.Wasm.Wax.Full.Render.Tests
