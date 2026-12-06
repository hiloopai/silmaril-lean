module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamETrees

@[expose] public section

/-! # The production decompiler on modules of numeric-signature functions with direct calls

`decompile_etreesMod` covers **every** list `fs` of (export name, (signature, body)) entries. Each
function has its own single-result numeric signature over `i32`, `i64`, `f32` and `f64`, and an
`ETree` body made of locals, integer constants and operators, and direct calls with
heterogeneously typed operands. The production `Convert.decompile` of `etreesMod fs` returns
`etreesAst fs`. `etreesMod_valid` proves `ModuleValid`.

**The hypotheses** are all explicit conditions on the input data:

* `fs.length < 2 ^ 32`: exact function and type indices;
* distinct export names, which validation requires;
* `paramsBounded fs`: every signature has fewer than `2 ^ 32` parameters, so local indices are
  exact;
* `typesOk fs`, decidable: every body has its function's result type under `ETree.ty?`. A call
  needs an existing callee whose parameters are exactly its operands' types. Validation needs
  this.

There is no acyclicity condition. Nothing about the decompiler's output or success is assumed.

**The proof** uses the production function and local tables:

* production `types?` on one rec group per function returns the signatures' definitions
  (`NumSig.Thms`), and function `i` has type `i`;
* production `funcCheck` and `Stack.funcState?` build each body context from that definition;
* in the body context, local `k` is parameter `k` and function `j` has its signature;
* every well-typed body is reified (`Reify.Thms`: `reifies_local`, `reifies_bin`, `reifies_call`,
  and the integer-constant case);
* validation, fold, the type fields and the function fields follow.

`decompile_hetero` and `decompile_recursive` are concrete instances checked by the kernel.

**Scope:** floats are passed through as parameters, results and call operands only. There are no
float constants or operators, multi-value results, conversions, render, parse, lowering or
bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any number of numeric-signature functions with direct calls.** -/
theorem decompile_etreesMod (fs : List (String × EFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : paramsBounded fs) (htys : typesOk fs = true) :
    Convert.decompile (etreesMod fs) = .ok (etreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP.decompile_etrees fs hlen hnd hb htys

/-- The module is valid under the same hypotheses. -/
theorem etreesMod_valid (fs : List (String × EFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hb : paramsBounded fs) (htys : typesOk fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (etreesMod fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.ETreesP.validate_etrees fs hlen hnd hb htys)

/-- `f_0 : (i32, i64, f64) → i64` returns `x_1`. `f_1 : (i64, f64) → i64` calls
`f_0(5, x_0 + (1 : i64), x_1)`, with operands of three different types. -/
def heteroFns : List (String × EFn) :=
  [("a", (([.int .i32, .int .i64, .float .f64], .int .i64), .local 1)),
   ("b", (([.int .i64, .float .f64], .int .i64),
     .call 0 [.int .i32 5, .bin .i64 .add (.local 0) (.int .i64 1), .local 1]))]

/-- **Kernel-checked witness: a heterogeneous call.** -/
theorem decompile_hetero : Convert.decompile (etreesMod heteroFns) = .ok (etreesAst heteroFns) :=
  decompile_etreesMod heteroFns (by decide) (by decide) (by decide) (by decide)

/-- `f_0 : (f64, i32) → f64` calls itself as `f_0(x_0, x_1 - 1)`. `f_1 : () → i32` calls itself
with no operands, as `f_1() + 7`. -/
def recursiveFns : List (String × EFn) :=
  [("loop", (([.float .f64, .int .i32], .float .f64),
     .call 0 [.local 0, .bin .i32 .sub (.local 1) (.int .i32 1)])),
   ("spin", (([], .int .i32), .bin .i32 .add (.call 1 []) (.int .i32 7)))]

/-- **Kernel-checked witness: recursive calls**, including a zero-argument self-call. -/
theorem decompile_recursive :
    Convert.decompile (etreesMod recursiveFns) = .ok (etreesAst recursiveFns) :=
  decompile_etreesMod recursiveFns (by decide) (by decide) (by decide) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param
