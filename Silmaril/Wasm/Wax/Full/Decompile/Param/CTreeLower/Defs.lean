module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # The open lowering obligation for the constant-tree family

`Task.lowerCTree t c` states the lowering half of the constant-tree compile side. Every module equal
to `ctreeAst t c` up to locations lowers, by production `Lower.lowerModule`, to
`ctreeLowered t c`.

It is a tracked obligation, not a theorem. No result in this library assumes it or claims it.
`resolveToCore_ctreeLowered` (`CTreeResolve.Thms`) does not depend on it.

* Through `ctreeLowered`, it would state that lowering folds a constant's unary minus into the
  literal spelling `Literal.intSpelling b`, and that the `i64` ascription becomes the width of
  `i64.const`. Today that is modeled behavior confirmed only by the sample tests.
* It is success-only: it says nothing about failures or their messages, and nothing about source
  locations beyond `SameUpToLoc`.
* `CTreeResolve.Tests` checks it on samples for `ctreeAst` itself. A proof needs production `Lower`
  to be total on this path, which belongs to the lowering lane. It has the same shape as
  `Task.lowerTree` (`OpTreePipeline.Defs`), with one extra leaf. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Open obligation (lowering lane).** Every module equal to `ctreeAst t c` up to locations
lowers to `ctreeLowered t c`. -/
def Task.lowerCTree (t : Silmaril.Wasm.IntType) (c : CTree t) : Prop :=
  ∀ p, SameUpToLoc p (ctreeAst t c) → Lower.lowerModule p = .ok (ctreeLowered t c)

end Silmaril.Wasm.Wax.Full.Decompile.Param
