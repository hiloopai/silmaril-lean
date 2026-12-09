module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs

/-! # Executable regression tests: local writes

These `#guard`s run production `Convert.decompile` in the interpreter. They are executable
evidence on samples, not proofs. They check decompiler output only: no round trip, and no claim
about semantics, text or bytes.

* **Mixed write/read body.** A body shaped like `exMixed` (`Writes.Thms`), with the `tee`
  writing local 1 because `f_0 : (i32, i32) → i32` has only two locals, decompiles to exactly
  `x_1 = x_0 + 1` followed by `tee x_1 = x_1 + x_0`, in that order.
* **A write stops operand folding.** The body of `exOrder` decompiles to three statements:
  `x_0`, then `x_0 = 5`, then `_ + x_0`. The earlier `local.get` is not folded into the `add`
  across the `local.set`, which is the structural fold barrier. A guard checks that the folded
  single expression `x_0 + x_0` is a different result.
* **A write keeps its operand's prefix.** In `f32.sqrt(4.0)` stored by `local.set 0`,
  production hoists the literal ahead of the write: the body is `4.0` and then
  `x_0 = _.sqrt()`.
* **`tee` inside expressions.** `(tee x_1 = x_0) + x_1`, `(tee x_1 = 4.0).sqrt()` and
  `do i32 { tee x_1 = x_0 }` are production's exact bodies for the code of `exTeeAdd`,
  `exTeeSqrt` and `exTeeBlock` (`Writes.Thms`). Under `sqrt`, the `tee` keeps the literal inline,
  where the bare `sqrt(4.0)` hoists it (two statements). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.WritesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev WI := Silmaril.Wasm.Instr

def st (ps rs : List Silmaril.Wasm.NumType) : Silmaril.Wasm.SubType :=
  ⟨true, [], .func ⟨ps.map (.num ·), rs.map (.num ·)⟩⟩
def ti (n : Nat) : Silmaril.Wasm.TypeIdx := ⟨Convert.idx n⟩

/-- The decompiled body of the single function of type `ps → rs` with body `body`. -/
def oneBody (ps rs : List Silmaril.Wasm.NumType) (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile { types := [⟨[st ps rs]⟩], funcs := [.mk (ti 0) [] body] } with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def g (k : Nat) : WI := .localGet ⟨Convert.idx k⟩
def set (k : Nat) : WI := .localSet ⟨Convert.idx k⟩
def tee (k : Nat) : WI := .localTee ⟨Convert.idx k⟩
def x (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))
def i32s : List Silmaril.Wasm.NumType := [.int .i32, .int .i32]

-- Mixed write/read: `x_1 = x_0 + 1; tee x_1 = x_1 + x_0`.
#guard oneBody i32s [.int .i32]
    [g 0, .intConst .i32 1, .intBinOp .i32 .add, set 1, g 1, g 0, .intBinOp .i32 .add, tee 1] ==
  some [setWax 1 (binBody .add (x 0) (litWax .i32 1)), teeWax 1 (binBody .add (x 1) (x 0))]

-- A write stops operand folding: `x_0; x_0 = 5; _ + x_0`.
#guard oneBody i32s [.int .i32] [g 0, .intConst .i32 5, set 0, g 0, .intBinOp .i32 .add] ==
  some [x 0, setWax 0 (litWax .i32 5), binBody .add Convert.hole (x 0)]
#guard oneBody i32s [.int .i32] [g 0, .intConst .i32 5, set 0, g 0, .intBinOp .i32 .add] !=
  some [setWax 0 (litWax .i32 5), binBody .add (x 0) (x 0)]

-- A write keeps its operand's prefix: `4.0; x_0 = _.sqrt()`.
#guard oneBody [.float .f32] [] [.floatConst .f32 0x40800000#32, .floatUnOp .f32 .sqrt, set 0] ==
  some [floatWax .f32 0x40800000#32, setWax 0 (funopWax .sqrt Convert.hole)]

-- `tee` inside expressions.
def lit4 : Instr Loc := floatWax .f32 0x40800000#32
#guard oneBody i32s [.int .i32] [g 0, tee 1, g 1, .intBinOp .i32 .add] ==
  some [binBody .add (teeWax 1 (x 0)) (x 1)]
#guard oneBody [.float .f32, .float .f32] [.float .f32]
    [.floatConst .f32 0x40800000#32, tee 1, .floatUnOp .f32 .sqrt] ==
  some [funopWax .sqrt (teeWax 1 lit4)]
#guard (oneBody [.float .f32, .float .f32] [.float .f32]
    [.floatConst .f32 0x40800000#32, .floatUnOp .f32 .sqrt]).map List.length == some 2
#guard oneBody i32s [.int .i32] [.block (.value (.num (.int .i32))) [g 0, tee 1]] ==
  some [Convert.mk (.block none ⟨[], [Convert.numType (.int .i32)]⟩ (Convert.L [teeWax 1 (x 0)]))]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.WritesTests
