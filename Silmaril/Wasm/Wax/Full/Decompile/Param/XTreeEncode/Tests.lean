module

import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTrees.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms

/-! # Tests: production `encInstrs` on `XTree` code

* A nested representative `rep` (an `if` whose branches are a `block` around a call with a
  `tee` operand and a negative constant, and a saturating truncation of an `f64` constant):
  its exact bytes, kernel-checked through `.toOption` and checked again in the interpreter, and
  its bound `xBound rep = 48` against its 29 bytes.
* The guard is necessary: `i32.extend32_s` is rejected by the encoder and fails `encOk`.
* The function code of the existing representatives `callTeeFns` and `unaryFns`
  (`XTrees.Thms`) encodes within `xsetsBound f.sets + xBound f.body`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncodeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `if (x_0) { block { f_1(tee x_2 = x_0, -200) } } else { i32.trunc_sat_f64_s(0.0) }`. -/
def rep : XTree :=
  .ite (.int .i32) (.local 0)
    (.block (.int .i32) (.call 1 [.tee 2 (.local 0), .int .i32 (-200)]))
    (.cvt (.truncSat .f64 .i32 .signed) (.flt .f64 0))

/-- `local.get 0; if i32; block i32; local.get 0; local.tee 2; i32.const -200; call 1; end;
else; f64.const 0; i32.trunc_sat_f64_s; end`. -/
def repBytes : List UInt8 :=
  [0x20, 0x00, 0x04, 0x7F, 0x02, 0x7F, 0x20, 0x00, 0x22, 0x02, 0x41, 0xB8, 0x7E, 0x10, 0x01,
   0x0B, 0x05, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0xFC, 0x02, 0x0B]

theorem rep_encInstrs_toOption : (encInstrs rep.code).toOption = some repBytes := by
  decide +kernel

theorem rep_encInstrs : encInstrs rep.code = .ok repBytes := by
  have h := rep_encInstrs_toOption
  cases he : encInstrs rep.code with
  | error e => rw [he] at h; cases h
  | ok bs => rw [he] at h; cases h; rfl

example : rep.encOk = true := by decide

example : xBound rep = 48 := by decide

example : repBytes.length ≤ xBound rep := by decide

/-- The general theorem applies to `rep`, and its bytes are `repBytes`. -/
example : ∃ bs, encInstrs rep.code = .ok bs ∧ bs.length ≤ xBound rep :=
  encInstrs_xtree_bound rep (by decide)

#guard (encInstrs rep.code).toOption == some repBytes
#guard xBound rep == 48

/-! ## The guard is necessary -/

/-- `i32.extend32_s` does not exist: the encoder rejects it and it fails the guard. -/
example : (encInstrs (XTree.iun .i32 (.extend .i32) (.local 0)).code).toOption = none := by
  decide +kernel

example : (XTree.iun .i32 (.extend .i32) (.local 0)).encOk = false := by decide

#guard (encInstrs (XTree.iun .i32 (.extend .i32) (.local 0)).code).toOption == none

/-! ## The existing representatives -/

/-- The code of `f` encodes within `xsetsBound f.sets + xBound f.body` bytes. -/
def fits (f : XFnL) : Bool :=
  match encInstrs f.toB.code with
  | .ok bs => decide (bs.length ≤ xsetsBound f.sets + xBound f.body)
  | .error _ => false

example : (callTeeFns.all fun p => fits p.2) = true := by decide +kernel

example : (unaryFns.all fun p => fits p.2) = true := by decide +kernel

/-- The general theorem applies to them through their typing check. -/
example (p : String × XFnL) (hp : p ∈ callTeeFns) :
    ∃ bs, encInstrs p.2.toB.code = .ok bs ∧ bs.length ≤ xsetsBound p.2.sets + xBound p.2.body :=
  encInstrs_xfn_bound_of_xtypesOkL callTeeFns (by decide) p hp

example (p : String × XFnL) (hp : p ∈ unaryFns) :
    ∃ bs, encInstrs p.2.toB.code = .ok bs ∧ bs.length ≤ xsetsBound p.2.sets + xBound p.2.body :=
  encInstrs_xfn_bound_of_xtypesOkL unaryFns (by decide) p hp

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncodeTests
