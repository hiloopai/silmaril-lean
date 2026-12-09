module

import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: numeric conversions (wrap and extend)

These `#guard`s run production `Convert.decompile` and `validate?` on one-function modules. They
are executable evidence on samples, not proofs. They check one direction only: no round trip and
no semantic claim. The kernel-checked instances are in `Cvt.Thms`. The expected expressions are
written as concrete casts (`as i32`, `as i64_s`, `as i64_u`), not through `cvtWax`.

* **Inline:** `x_1 as i32`, `x_0 as i64_s`, `x_0 as i64_u`.
* **Hoisted literal:** `5; _ as i64_s`.
* **Cast hoisted by a conversion:** `x_1 as i32; _ as i64_s`.
* **Method result inline:** `x_2.to_bits() as i32`.
* **Width mismatch:** `i32.wrap_i64` on an `i32` operand fails production validation, and
  `Convert.decompile` returns an error. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CvtTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

abbrev WI := Silmaril.Wasm.Instr

/-- A one-function module with parameters `i32, i64, f64` and result `r`. -/
def oneMod (r : Silmaril.Wasm.NumType) (body : List WI) : Silmaril.Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[.num (.int .i32), .num (.int .i64), .num (.float .f64)],
      [.num r]⟩⟩]⟩]
    funcs := [.mk ⟨Convert.idx 0⟩ [] body] }

def oneBody (r : Silmaril.Wasm.NumType) (body : List WI) : Option (List (Instr Loc)) :=
  match Convert.decompile (oneMod r body) with
  | .ok m => match m.getLast? with
    | some ⟨.func _ _ _ (_, b) _, _⟩ => some b
    | _ => none
  | .error _ => none

def g (k : Nat) : WI := .localGet ⟨Convert.idx k⟩
def x (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))
def asI32 (a : Instr Loc) : Instr Loc := Convert.mk (.cast a (.valtype .i32))
def asI64s (a : Instr Loc) : Instr Loc := Convert.mk (.cast a (.signedtype .i64 .signed false))
def asI64u (a : Instr Loc) : Instr Loc := Convert.mk (.cast a (.signedtype .i64 .unsigned false))

#guard oneBody (.int .i32) [g 1, .convert .wrap] == some [asI32 (x 1)]
#guard oneBody (.int .i64) [g 0, .convert (.extend .signed)] == some [asI64s (x 0)]
#guard oneBody (.int .i64) [g 0, .convert (.extend .unsigned)] == some [asI64u (x 0)]
#guard oneBody (.int .i64) [.intConst .i32 5, .convert (.extend .signed)] ==
  some [litWax .i32 5, asI64s Convert.hole]
#guard oneBody (.int .i64) [g 1, .convert .wrap, .convert (.extend .signed)] ==
  some [asI32 (x 1), asI64s Convert.hole]
#guard oneBody (.int .i32) [g 2, .convert (.reinterpretInt .f64), .convert .wrap] ==
  some [asI32 (Convert.method "to_bits" (x 2) [])]
#guard (Silmaril.Wasm.Validation.validate? (oneMod (.int .i32) [g 0, .convert .wrap])).isNone &&
  (oneBody (.int .i32) [g 0, .convert .wrap]).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CvtTests
