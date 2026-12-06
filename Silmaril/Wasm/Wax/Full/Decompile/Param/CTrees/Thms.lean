module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTrees.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTrees

@[expose] public section

/-! # The production decompiler on any number of mixed-width constant-tree functions

`decompile_ctreesMod` covers **every** list `fs` of (export name, `⟨t, c⟩`) pairs with fewer than
`2 ^ 32` entries and pairwise distinct names. Each `⟨t, c⟩` is an `i32` or `i64` constant tree
over two parameters: parameters, constants of every bit pattern, and all fifteen integer binary
operators. The production `Convert.decompile` of `ctreesMod fs` returns `ctreesAst fs`:

* the type fields `t_0` (`i32`) and `t_1` (`i64`);
* then, for each `i` in order, the field of function `i`: named `f_i`, typed `t_0` or `t_1` by its
  width, with its own parameters `x_0` and `x_1` of that width, the body `c.wax`, and exported as
  `fs[i].1`.

`ctreesMod_valid` proves that the module is valid (`ModuleValid`) under the same hypotheses.

**The hypotheses are the profile's side conditions:**

* `fs.length < 2 ^ 32` is a sufficient bound. It makes each export index `fidx i` the exact index
  `i`, so that the exports name distinct functions. It is not claimed to be necessary;
* distinct names: export names must be unique for the module to validate.

**The proof** inducts over each list traversal of the production code (the function-type `mapM`,
the per-function check, the fold, the export bookkeeping and the field `mapM`). Each function's
step is proved once, for any list, width and tree, from the single-tree proof facts behind
`decompile_ctreeMod` (`checkSeq_ccode`, `foldSeq_ccode` and `forest_cterm` in the `ParamCTree`
proofs). The export bookkeeping is the shared proof module `ParamFuncExports`, which
`decompile_manyConstI32` now uses too.

**Scope:** `treeMod` and `manyConstI32` have one-type sections, so they are not instances of this
profile, and no specialization is claimed. Only decompile is covered here: render, lex, parse,
lowering, resolve and bytes are not covered for this profile.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any number of mixed-width constant-tree functions.** -/
theorem decompile_ctreesMod (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) :
    Convert.decompile (ctreesMod fs) = .ok (ctreesAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreesP.decompile_ctrees fs hlen hnd

/-- The module is valid under the same hypotheses. -/
theorem ctreesMod_valid (fs : List (String × CFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) : Silmaril.Wasm.Validation.ModuleValid (ctreesMod fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.CTreesP.validate_ctrees fs hlen hnd)

end Silmaril.Wasm.Wax.Full.Decompile.Param
