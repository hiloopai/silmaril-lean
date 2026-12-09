module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTrees

@[expose] public section

/-! # The production decompiler on constant-tree modules with direct calls

`decompile_ktreesMod` covers **every** list `fs` of (export name, `⟨t, c⟩`) pairs, where each `c`
is a `KTree t`: parameters, constants of every bit pattern, all fifteen integer binary operators,
and direct calls `call j a b`. The production `Convert.decompile` of `ktreesMod fs` returns
`ktreesAst fs`, with each call written `f_j(a, b)`. `ktreesMod_valid` proves `ModuleValid`.

**The hypotheses:**

* `fs.length < 2 ^ 32`: a sufficient bound for exact function indices, as for `ctreesMod`;
* distinct export names, required for validation;
* `callsOk fs`, decidable: every `call j` in function `i` names an existing function whose width
  is function `i`'s width. Validation needs this, because `call j` must find function `j` with
  parameters and result of the operands' width.

There is no acyclicity condition: a function may call itself or a later function.

**The proof** uses the actual body context of the containing module. Function `i`'s body is
checked and folded in the module context extended with its two parameters. In that context,
function `j` has the type of its width (the `bodyOf_func` lemma in the proofs). Each body is then
reified (`Reify.Thms`) by induction on the tree, using `reifies_ctree` for leaves, `reifies_bin`
and `reifies_call`. Validation, fold and fields follow from the reification. The module-level
steps follow `decompile_ctreesMod`, whose proof is unchanged.

`decompile_selfCall` and `decompile_crossCall` are concrete instances checked by the kernel: a
self-call, and a module whose `i32` function calls another `i32` function under an operator while
an `i64` function calls itself.

**Not covered:** calls across widths, other callee shapes, render, parse, lowering, and bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any number of constant-tree functions with direct calls.** -/
theorem decompile_ktreesMod (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    Convert.decompile (ktreesMod fs) = .ok (ktreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesP.decompile_ktrees fs hlen hnd hcalls

/-- The module is valid under the same hypotheses. -/
theorem ktreesMod_valid (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (ktreesMod fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreesP.validate_ktrees fs hlen hnd hcalls)

/-- A single exported function that calls itself with its parameters swapped. -/
def selfCallFns : List (String × KFn) := [("run", ⟨.i32, .call 0 (.param 1) (.param 0)⟩)]

/-- **Kernel-checked witness: a self-call.** The decompiled body is `f_0(x_1, x_0)`. -/
theorem decompile_selfCall : Convert.decompile (ktreesMod selfCallFns) = .ok (ktreesAst selfCallFns) :=
  decompile_ktreesMod selfCallFns (by decide) (by decide) (by decide)

/-- Three functions. `f_0 : i32` subtracts; `f_1 : i64` calls itself; `f_2 : i32` calls `f_0` on
`(5).rotl(x_1)` and `x_0 - -1`, then adds `x_0`. -/
def crossCallFns : List (String × KFn) :=
  [("a", ⟨.i32, .bin .sub (.param 0) (.param 1)⟩),
   ("b", ⟨.i64, .call 1 (.lit (BitVec.ofInt 64 (-3))) (.param 1)⟩),
   ("c", ⟨.i32, .bin .add (.call 0 (.bin .rotl (.lit 5) (.param 1))
      (.bin .sub (.param 0) (.lit (BitVec.ofInt 32 (-1))))) (.param 0)⟩)]

/-- **Kernel-checked witness: calls between functions and under an operator, at both widths.** -/
theorem decompile_crossCall :
    Convert.decompile (ktreesMod crossCallFns) = .ok (ktreesAst crossCallFns) :=
  decompile_ktreesMod crossCallFns (by decide) (by decide) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param
