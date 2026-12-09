module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallDecompile

@[expose] public section

/-! # The production decompiler on `LCall` modules

`decompile_lcMod` covers **every** list `fs` of (export name, `LCFn`) pairs (`LCall.Defs`). Each
function has a width `t`, two parameters and `nl` declared locals of that width; its body writes
any local (`x_k := a`, parameters included) and then returns a value. Expressions read locals,
use constants and the integer binary operators of width `t`, and make direct calls
`call j a b`. The production `Convert.decompile` of the Core module `lcMod fs` returns exactly
the expected source AST `lcAst fs` (`LCallAst.Defs`): the two type fields, then for function `i`
the declarations `let x_{2+j}: T`, the writes `x_k = a`, and the value, with each call written
`f_j(a, b)`. `lcMod_valid` proves `ModuleValid` under the same hypotheses.

**The hypotheses:**

* `fs.length < 2 ^ 32`: a sufficient bound for exact function and call indices;
* distinct export names, required for validation;
* `lcCallsOk fs`, decidable: every `call j` names an existing function whose width is the
  caller's width. Validation needs this, because `call j` must find function `j` with parameters
  and result of the operands' width.

Local indices are below `2 + nl < 2 ^ 32` by construction (`LCFn.bounded`), and every local has
the function's width, so they need no premise. There is no acyclicity condition: a function may
call itself or a later function. There is no fuel and no size bound beyond the above.

**The proof** checks, folds and converts each body in the actual body context of the
containing module (parameters, then declared locals, all initialized). Trees are reified with
`Reify.Thms`, each write is a statement by `Writes.Thms.reifiesS_set`, and `forest_seq` composes
them. The module-level steps follow the fixed two-type section of `decompile_ktreesMod`.

**Not covered:** calls across widths, other callee shapes, `local.tee`, structured bodies,
render, parse, lowering and bytes. Kernel-checked instances and executable samples are in
`LCallDecompile.Tests`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any `LCall` module**: production `Convert.decompile` returns `lcAst fs`. -/
theorem decompile_lcMod (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hc : lcCallsOk fs = true) :
    Convert.decompile (lcMod fs) = .ok (lcAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP.decompile_lcMod fs hlen hnd hc

/-- The module is valid under the same hypotheses. -/
theorem lcMod_valid (fs : List (String × LCFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hc : lcCallsOk fs = true) :
    Silmaril.Wasm.Validation.ModuleValid (lcMod fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.LCallDecompileP.validate_lc fs hlen hnd hc)

end Silmaril.Wasm.Wax.Full.Decompile.Param
