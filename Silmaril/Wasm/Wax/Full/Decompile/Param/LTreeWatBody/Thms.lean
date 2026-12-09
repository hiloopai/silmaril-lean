module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeWatBody

/-! # The WAT body of an `LFn`: printer lines, tokens, and the source-WAT read

This is the smallest missing printer/reader piece of the `LFn` WAT image (#8720). It is stated
for the body only: no module, layout or `textCore` claim. The body is the lowered `lTcode f`, in
which every operator-tree leaf `local.get $x_k` may name **any** local, a parameter or a
declared local.

* **Printer** (`flatAt_lTcode`). Every body instruction is one flat printer line at depth `1`.
  Its words are `local.get`/`local.set` with `$x_k`, or one binary-operator keyword. A local
  name `$x_k`, `k < 2 + nl < 2 ^ 32`, is a plain word of at most 23 characters.
* **Tokens** (`flatAtoms_lTcode`). Those lines' word atoms are exactly `lToks f`.
* **Reader** (`expr_lToks`). In any context whose locals are named `x_0, …, x_{nl+1}` in order,
  production `Source.expr?` reads `lToks f` as exactly `lBodyCode f`. Each `$x_k` resolves to
  `k`, so a leaf reading a declared local resolves the same way as a parameter read.

There is no premise beyond `LFn`'s own bound `2 + nl < 2 ^ 32`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- **Printer**: every body instruction of `lLowered f` is a flat line at depth `1`. -/
theorem flatAt_lTcode (f : LFn) : ∀ i ∈ lTcode f, FlatAt 1 i (dWords i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.flatAt_lTcode f

/-- **Tokens**: the printed body's word atoms are `lToks f`. -/
theorem flatAtoms_lTcode (f : LFn) : flatAtoms dWords (lTcode f) = lToks f :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.flatAtoms_lTcode f

/-- **Reader**: `Source.expr?` reads the body's tokens as exactly `lBodyCode f`, in a context
whose locals are named `x_0, …, x_{nl+1}`. -/
theorem expr_lToks (I : IdCtx) (f : LFn)
    (hI : I.locals = (List.range (2 + f.nl)).map fun j => some (Convert.localName j)) :
    (Source.expr? I (lToks f)).map Subtype.val = some (lBodyCode f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.lexpr I f hI

end Silmaril.Wasm.Wax.Full.Decompile.Param
