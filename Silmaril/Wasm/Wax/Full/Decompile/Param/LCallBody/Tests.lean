module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms

@[expose] public section

/-! # Tests for `lowerModule_lcAst`

**Kernel-checked.** `lowerModule_lcAst` applies to sample modules with every premise decided
(`decide`): distinct export names, `lcCallsOk` and the depth bound. The samples have two
functions (one `i64`), declared locals written with calls and rotations, literals (the signed
minimum included), operators and calls between functions. The conclusion holds at every module
equal to `lcAst` up to locations, `lcAst` itself included. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBodyTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `f_0 : i32`, one declared local: `x_2 = f_0(x_0, 7)`; value `x_2 + x_1`. -/
def g32 : LCFn :=
  { t := .i32, nl := 1, ws := [(2, .call 0 (.local 0) (.lit 7))],
    e := .bin .add (.local 2) (.local 1), bounded := by decide }

/-- `f_1 : i64`, two declared locals: `x_3 = x_1.rotl(5)`, `x_2 = x_3 - i64::MIN`; value
`f_1(x_2, x_0 * 3)`. -/
def g64 : LCFn :=
  { t := .i64, nl := 2,
    ws := [(3, .bin .rotl (.local 1) (.lit 5)),
      (2, .bin .sub (.local 3) (.lit (BitVec.intMin 64)))],
    e := .call 1 (.local 2) (.bin .mul (.local 0) (.lit 3)), bounded := by decide }

def sample : List (String × LCFn) := [("a", g32), ("b", g64)]

/-- **The module theorem on the sample**, every premise decided (kernel-checked). -/
theorem lowerModule_sample (p : Module Loc) (hp : SameUpToLoc p (lcAst sample)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns sample)) :=
  lowerModule_lcAst sample (by decide) (by decide) (by decide) p hp

/-- On `lcAst` itself (kernel-checked). -/
example : Lower.lowerModule (lcAst sample) = .ok (multiLowered (lcFns sample)) :=
  lowerModule_sample _ ((sameUpToLoc_iff Loc.dummy).mpr rfl)

/-- The per-function obligation on the sample (kernel-checked). -/
example : Task.lcFnBodies sample := lcFnBodies_of sample (by decide) (by decide)

/-- A call to a function index that does not exist is rejected by `lcCallsOk`. -/
example : lcCallsOk [("a", { g32 with ws := [(2, .call 1 (.local 0) (.lit 7))] })] = false := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBodyTests
