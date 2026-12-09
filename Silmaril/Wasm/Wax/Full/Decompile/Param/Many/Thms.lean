module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMany

@[expose] public section

/-! # The production decompiler on any number of exported constant functions

`decompile_manyConstI32` holds for **every** list `fs` of (export name, literal) pairs with
fewer than `2 ^ 32` entries and pairwise distinct names. The production `Convert.decompile` of
`manyConstI32 fs` returns `manyConstAst fs`:
- the type field `t_0`;
- then, for each `i` in order, the field of function `i`, named `f_i`, typed `t_0`, with body
  `Convert.intLit .i32 (fs[i]).2` and exported as `(fs[i]).1`.

**The two hypotheses are sufficient conditions on the profile:**
- `fs.length < 2 ^ 32` is a sufficient bound. It makes each `fidx i` the exact index `i`, so that
  the exports name distinct functions. It is not claimed to be necessary for abstract module
  validity;
- distinct names: export names must be unique for the module to validate.

**The proof** is an induction over each list traversal of the production code, not an
enumeration of fixed function counts:
- validation (`checkModule?`): the function-type `mapM`, the per-function check `allPairs`, the
  export `mapM`, and the export-name `Nodup` test;
- `Stack.foldModule?`: the `foldFunc?` `mapM`;
- the export-order check: `loweredExports` with a filter lemma for distinct export indices;
- the field `mapM` over `funcs.zip bodies |>.zipIdx`.

Each per-function step is proved once, by kernel evaluation, against a context that holds the
whole list symbolically.

**Not covered:** rendering and parsing for a variable list, lowering, the byte entry, and the
name section. Names are the generated `t_0` and `f_i`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, any number of exported constant functions.** -/
theorem decompile_manyConstI32 (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) :
    Convert.decompile (manyConstI32 fs) = .ok (manyConstAst fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_many fs hlen hnd

/-- The module is valid under the same hypotheses. -/
theorem manyConstI32_valid (fs : List (String × BitVec 32)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) : Silmaril.Wasm.Validation.ModuleValid (manyConstI32 fs) :=
  Silmaril.Wasm.Validation.validate?_isSome_iff.mp
    (Proofs.Wasm.Wax.Full.Decompile.Param.validate_many fs hlen hnd)

/-- The two-function profile is the two-element instance. -/
theorem twoConstI32_eq (b₁ b₂ : BitVec 32) :
    twoConstI32 b₁ b₂ = manyConstI32 [("a", b₁), ("b", b₂)] := rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
