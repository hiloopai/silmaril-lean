module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms

@[expose] public section

/-! # Tests for `lowerModule_lcAst_total`

The statement test quantifies over arbitrary functions and locations. The two fixtures
decide distinct export names and `lcCallsOk` in the kernel.
* `sample`: two functions (one `i64`), declared locals written with calls and rotations,
  literals (the signed minimum included) and operators. Both of its calls are **self calls**
  (`f_0` calls `f_0`, `f_1` calls `f_1`).
* `crossSample`: two `i32` functions with different lowered bodies that **call each other**
  (`f_0` calls `f_1`, `f_1` calls `f_0`), so elaboration's callee lookup goes beyond the caller
  itself. Their exact lowered bodies are pinned below. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBodyTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Pin the uncapped API independently of any concrete module's depth. -/
example : ∀ (fs : List (String × LCFn)), (fs.map Prod.fst).Nodup → lcCallsOk fs = true →
    ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs)) :=
  lowerModule_lcAst_total

/-- A write with arbitrarily many nested self calls, followed by a read of the written local. -/
private def nested : Nat → LCTree .i32 3
  | 0 => .local 0
  | n + 1 => .call 0 (nested n) (.local 1)

private def nestedWrite (n : Nat) : List (String × LCFn) :=
  [("f", { t := .i32, nl := 1, ws := [(2, nested n)], e := .local 2, bounded := by decide })]

private theorem nested_ok (n : Nat) : (nested n).callsOk [.i32] = true := by
  induction n <;> simp_all [nested, LCTree.callsOk]

private theorem nested_depth (n : Nat) : (nested n).elabDepth = 2 * n := by
  induction n <;> simp_all [nested, LCTree.elabDepth, Nat.mul_succ]

example (n : Nat) : lcDepth (nestedWrite n) = 2 * n := by
  simp [lcDepth, nestedWrite, LCFn.elabDepth, LCTree.elabDepth, nested_depth]

example (n : Nat) (p : Module Loc) (hp : SameUpToLoc p (lcAst (nestedWrite n))) :
    Lower.lowerModule p = .ok (multiLowered (lcFns (nestedWrite n))) :=
  lowerModule_lcAst_total _ (by simp [nestedWrite])
    (by simp [lcCallsOk, nestedWrite, LCFn.callsOk, LCTree.callsOk, nested_ok]) p hp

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
  lowerModule_lcAst_total sample (by decide) (by decide) p hp

/-- On `lcAst` itself (kernel-checked). -/
example : Lower.lowerModule (lcAst sample) = .ok (multiLowered (lcFns sample)) :=
  lowerModule_sample _ ((sameUpToLoc_iff Loc.dummy).mpr rfl)

/-- The per-function obligation on the sample (kernel-checked). -/
example : Task.lcFnBodies sample := lcFnBodies_total sample (by decide)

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

/-- **The module theorem on the cross-function sample**, every premise decided
(kernel-checked). -/
theorem lowerModule_crossSample (p : Module Loc) (hp : SameUpToLoc p (lcAst crossSample)) :
    Lower.lowerModule p = .ok (multiLowered (lcFns crossSample)) :=
  lowerModule_lcAst_total crossSample (by decide) (by decide) p hp

/-- On `lcAst crossSample` itself (kernel-checked). -/
example : Lower.lowerModule (lcAst crossSample) = .ok (multiLowered (lcFns crossSample)) :=
  lowerModule_crossSample _ ((sameUpToLoc_iff Loc.dummy).mpr rfl)

/-- `f_0`'s lowered body: it ends with a call to `f_1`. -/
example : lcTcode h0 = [.localGet (.id (Convert.localName 0)), .const (tconst .i32 3), tcall 1] :=
  rfl

/-- `f_1`'s lowered body: the write, then a call to `f_0`. -/
example : lcTcode h1 =
    [.localGet (.id (Convert.localName 0)), .localGet (.id (Convert.localName 1)),
      .binOp (tnum .i32 .add), .localSet (.id (Convert.localName 2)),
      .localGet (.id (Convert.localName 2)), .localGet (.id (Convert.localName 1)), tcall 0] :=
  rfl

/-- A call to a function index that does not exist is rejected by `lcCallsOk`. -/
example : lcCallsOk [("a", { g32 with ws := [(2, .call 1 (.local 0) (.lit 7))] })] = false := by
  decide

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBodyTests
