module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Defs

/-! # Tests for the `LCall` lowering driver

* **Kernel-checked:** the driver theorem applies to a sample module, conditional on its
  per-function body obligation, and the inversion applies to `lcAst` itself.
* **Executable evidence (`#guard`, interpreter, not a proof):** production `Lower.lowerModule`
  on `lcAst fs` is exactly `multiLowered (lcFns fs)` for two samples:
  * `sample`: two functions (one `i64`), a declared local written with a call on the right,
    literals, operators and a rotation. Both of its calls are **self calls** (`f_0` calls `f_0`,
    `f_1` calls `f_1`);
  * `crossSample`: two `i32` functions with different bodies that **call each other** (`f_0`
    calls `f_1`, `f_1` calls `f_0`), so the callee lookup goes beyond the caller itself.

  This is what `Task.lcFnBodies` asks of elaboration and typed lowering; it is not proved here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLowerTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `f_0 : i32`, one declared local: `x_2 = f_0(x_0, 7)`; value `x_2 + x_1`. -/
def g32 : LCFn :=
  { t := .i32, nl := 1, ws := [(2, .call 0 (.local 0) (.lit 7))],
    e := .bin .add (.local 2) (.local 1), bounded := by decide }

/-- `f_1 : i64`, no declared local: `x_0 = x_1.rotl(5)`; value `f_1(x_0, x_1 * 3)`. -/
def g64 : LCFn :=
  { t := .i64, nl := 0, ws := [(0, .bin .rotl (.local 1) (.lit 5))],
    e := .call 1 (.local 0) (.bin .mul (.local 1) (.lit 3)), bounded := by decide }

def sample : List (String × LCFn) := [("a", g32), ("b", g64)]

/-- `f_0 : i32`, no declared local: value `f_1(x_0, 3)` (a call to the other function). -/
def h0 : LCFn :=
  { t := .i32, nl := 0, ws := [], e := .call 1 (.local 0) (.lit 3), bounded := by decide }

/-- `f_1 : i32`, one declared local: `x_2 = x_0 + x_1`; value `f_0(x_2, x_1)` (a call to the
other function). -/
def h1 : LCFn :=
  { t := .i32, nl := 1, ws := [(2, .bin .add (.local 0) (.local 1))],
    e := .call 0 (.local 2) (.local 1), bounded := by decide }

/-- Two same-width functions that call each other. -/
def crossSample : List (String × LCFn) := [("p", h0), ("q", h1)]

/-- The cross-function sample, from its per-function body obligation (kernel-checked). -/
example (hT : Task.lcFnBodies crossSample) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst crossSample)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns crossSample)) :=
  lowerModule_lcAst_of_task crossSample (by decide) hT p hp

/-- The driver, on the sample, from its per-function body obligation (kernel-checked). -/
example (hT : Task.lcFnBodies sample) (p : Module Loc) (hp : SameUpToLoc p (lcAst sample)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns sample)) :=
  lowerModule_lcAst_of_task sample (by decide) hT p hp

/-- The inversion, on `lcAst` itself (kernel-checked). -/
example : ∃ T0 T1 Ls, lcAst sample = ktreesAstAt (mK (lcFns sample)) T0 T1 Ls ∧
    Ls.length = sample.length ∧ LCBodiesOk sample Ls :=
  lcAstAt_of_sameUpToLoc sample ((sameUpToLoc_iff Loc.dummy).mpr rfl)

meta section

open Target

def instrEq : TInstr → TInstr → Bool
  | .localGet x, .localGet y => decide (x = y)
  | .localSet x, .localSet y => decide (x = y)
  | .const a, .const b => decide (a = b)
  | .binOp a, .binOp b => decide (a = b)
  | .call x, .call y => decide (x = y)
  | _, _ => false

def instrsEq : List TInstr → List TInstr → Bool
  | [], [] => true
  | a :: as, b :: bs => instrEq a b && instrsEq as bs
  | _, _ => false

def fieldEq : Text.ModuleField → Text.ModuleField → Bool
  | .types r, .types r' => decide (r = r')
  | .func i t l b e p, .func i' t' l' b' e' p' =>
      decide (i = i') && decide (t = t') && decide (l = l') && instrsEq b b' && decide (e = e') &&
        decide (p = p')
  | _, _ => false

def fieldsEq : List Text.ModuleField → List Text.ModuleField → Bool
  | [], [] => true
  | a :: as, b :: bs => fieldEq a b && fieldsEq as bs
  | _, _ => false

def modEq (m n : Text.Module) : Bool := decide (m.name = n.name) && fieldsEq m.fields n.fields

def onAst (fs : List (String × LCFn)) : Bool :=
  match Lower.lowerModule (lcAst fs) with
  | .ok m => modEq m (multiLowered (lcFns fs))
  | .error _ => false

#guard onAst sample
#guard onAst [("a", g32)]
#guard onAst crossSample
#guard !modEq (multiLowered (lcFns sample)) (multiLowered (lcFns [("a", g32), ("c", g64)]))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLowerTests
