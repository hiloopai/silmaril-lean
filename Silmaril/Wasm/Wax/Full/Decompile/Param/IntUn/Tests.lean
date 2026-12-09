module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: integer unary operators

These `#guard`s run production `Convert.decompile` and `validate?` on one-function modules. They
are executable evidence on samples, not proofs. They check one direction only: no round trip and
no semantic claim. The kernel-checked instances are in `IntUn.Thms`.

* **Method form:** `x_0.clz()` inline, and `x_0.extend8_s()` at `i32`.
* **Hoisted operand:** `popcnt(5)` gives the statements `5; _.popcnt()`.
* **Double-cast form:** `i64.extend32_s x_0` is `(x_0 as i32) as i64_s`.
* **Nested hoist:** `i64.clz(i64.extend32_s x_0)` gives `(x_0 as i32) as i64_s; _.clz()`.
* **Invalid width:** `i32.extend32_s` fails production validation, and `Convert.decompile`
  returns an error. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IntUnTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev WI := Silmaril.Wasm.Instr

def oneMod (t : Silmaril.Wasm.IntType) (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int t)], [.num (.int t)]⟩⟩]⟩]
    funcs := [.mk ⟨Convert.idx 0⟩ [] body] }

def oneBody (t : Silmaril.Wasm.IntType) (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (oneMod t body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def g0 : WI := .localGet ⟨Convert.idx 0⟩
def x0 : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName 0)))
def cast32 : Instr Loc := iunopWax (.extend .i32) x0

#guard oneBody .i32 [g0, .intUnOp .i32 .clz] == some [Convert.method "clz" x0 []]
#guard oneBody .i32 [g0, .intUnOp .i32 (.extend .i8)] == some [Convert.method "extend8_s" x0 []]
#guard oneBody .i32 [.intConst .i32 5, .intUnOp .i32 .popcnt] ==
  some [litWax .i32 5, Convert.method "popcnt" Convert.hole []]
#guard oneBody .i64 [g0, .intUnOp .i64 (.extend .i32)] == some [cast32]
#guard oneBody .i64 [g0, .intUnOp .i64 (.extend .i32), .intUnOp .i64 .clz] ==
  some [cast32, Convert.method "clz" Convert.hole []]
#guard (Silmaril.Wasm.Validation.validate? (oneMod .i32 [g0, .intUnOp .i32 (.extend .i32)])).isNone &&
  (oneBody .i32 [g0, .intUnOp .i32 (.extend .i32)]).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IntUnTests
