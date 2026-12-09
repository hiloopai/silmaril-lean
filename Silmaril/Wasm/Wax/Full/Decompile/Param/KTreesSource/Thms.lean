module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource

/-! # The source-WAT expression read of `KTree` bodies, named calls included

This is the body step of the multi-function source parse. It is separate from the field and
module steps, and makes no `field?`, `module?` or `parseSupported?` claim.

* **The document's body atoms are the source tokens** (`flatAtoms_ktcode`). The word atoms of
  a tree's flat body lines, as `KTreesWatLex`'s document holds them, are `KTree.srcToks`:
  * `local.get $x_k`;
  * `t.const` with the decimal spelling;
  * the operator mnemonic, `rotl` and `rotr` included;
  * `call $f_j`.
* **Named calls** (`index_kFuncNames`). In the function-name context `kFuncNames n`, which is
  `$f_0 … $f_(n-1)`, production `Source.index?` resolves `$f_j` to function index `j` for every
  `j < n`. This needs `n ≤ 2 ^ 32`, the bound of `Wasm.Idx.ofNat?`. The names are distinct
  (`funcName_inj`), so the first match is `j` itself.
* **The expression read** (`kexpr_srcToks`). Suppose a context's locals are the parameters
  `$x_0`, `$x_1`, its functions are `kFuncNames n` with `n ≤ 2 ^ 32`, and every call in the tree
  is below `n` (`callsBelow`). Then production `Source.expr?` reads `c.srcToks` as exactly
  `c.code`, with every call `call $f_j` resolved to `call j`.

The operator, constant and local steps reuse the operator- and constant-tree cursor lemmas.
The call step is new. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- The document's body atoms are the source tokens. -/
theorem flatAtoms_ktcode {t : IntType} (c : KTree t) : flatAtoms kWords c.tcode = c.srcToks :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource.flatAtoms_ktcode c

/-- **Named calls**: `$f_j` resolves to function index `j` in `kFuncNames n`. -/
theorem index_kFuncNames (n j : Nat) (hj : j < n) (hn : n ≤ 2 ^ 32) :
    (Source.index? (k := .func) (kFuncNames n) (.atom (.id (Convert.funcName j)))).map
      Subtype.val = some ⟨⟨j, by omega⟩⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource.index_funcName n j hj hn

/-- **The expression read** of a tree's body, calls resolved by name. -/
theorem kexpr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} (c : KTree t)
    (hc : c.callsBelow n = true) : (Source.expr? I c.srcToks).map Subtype.val = some c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource.kexpr_srcToks I h n hF hn t c hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
