module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCall.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs

@[expose] public section

/-! # WAT tokens of the `LCall` family

The family itself (`LCTree`, `LCFn`, `lcTcode`, `lcCode`, `lcFns`, `lcMod`, `lcCallsOk`) is in
the shared `LCall/Defs`. This file adds the one WAT-specific definition:
* `LCTree.srcToks`: the tree's WAT tokens, as the production reader returns them.

This file holds definitions only.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The WAT tokens the production reader gives for the tree's printed lines, in post-order. -/
def LCTree.srcToks {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → List Silmaril.Wasm.Text.SExp
  | .local k => [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))]
  | .lit b => [.atom (.sym (constKw t)), .atom (.sym (Literal.intSpelling b))]
  | .bin o a b => a.srcToks ++ b.srcToks ++ [.atom (.sym (opKeyword t o))]
  | .call j a b =>
    a.srcToks ++ b.srcToks ++ [.atom (.sym "call"), .atom (.id (Convert.funcName j))]

end Silmaril.Wasm.Wax.Full.Decompile.Param
