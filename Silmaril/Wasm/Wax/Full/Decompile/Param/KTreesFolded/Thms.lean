module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesFolded

/-! # Folded `KTree` bodies through the production folded cursor

This is the KTree instance of `FoldedCursor` (#9317), at the level of S-expressions. There is no
text, no field, module or `textCore` claim, and no validation claim; those steps are separate.

* **Postorder** (`ftree_code`). The folded tree `c.ftree` has postorder code `c.code`:
  * `(op a b)` and `(call $f_j a b)` give the operands' code, then the instruction;
  * the leaves `(local.get $x_k)` and `(t.const spelling)` give their own instruction.
* **The cursor hypothesis, discharged** (`ftree_reads`). `FTree.Reads` is proved at every
  generated node; it is not assumed. No generated head is `block`, `loop`, `try_table` or `if`.
  Production `Source.plain?` reads each node as exactly its instruction, leaving exactly the
  operands:
  * `local.get $x_k` (`plain_leaf`);
  * `t.const` with its decimal spelling (`plain_const`);
  * every operator mnemonic, rotations included (`plain_op`);
  * `call $f_j`, resolved by name (`plain_call`).
* **The folded body read** (`expr_ftree`). Production `Source.expr?` reads `[c.ftree.sexp]` as
  exactly `c.code`, under these explicit limits:
  * the context's locals are `$x_0`, `$x_1`;
  * its functions are `kFuncNames n`, with `n ≤ 2 ^ 32`;
  * every call in the tree is below `n`.

No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- The folded tree's postorder code is the tree's code. -/
theorem ftree_code {t : IntType} (c : KTree t) : c.ftree.code = c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFolded.ftree_code c

/-- **`FTree.Reads` at every generated node**, discharged from the production `plain?`
lemmas. -/
theorem ftree_reads (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} (c : KTree t)
    (hc : c.callsBelow n = true) : c.ftree.Reads I :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFolded.ftree_reads I h n hF hn c hc

/-- **The folded body read**: production `Source.expr?` reads `c.ftree.sexp` as `c.code`. -/
theorem expr_ftree (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} (c : KTree t)
    (hc : c.callsBelow n = true) :
    (Source.expr? I [c.ftree.sexp]).map Subtype.val = some c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesFolded.expr_ftree I h n hF hn c hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
