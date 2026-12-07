module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs

@[expose] public section

/-! # The WAT body of an `LFn`: tokens and Core code

`lTcode f`, the lowered body of `lLowered f`, prints one flat line per instruction:
* each write's tree code, then `local.set $x_k`;
* then the value tree's code.

Its word atoms are `lToks f`:
* a tree leaf `local.get $x_k` may name **any** local, a parameter or a declared local;
* a binary operator is one keyword.

`lBodyCode f` is the Core code those tokens read back as. It is the production body of `lMod f`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Formats.SExpEncoding

/-- A tree's WAT tokens: post-order, `local.get $x_k` at a leaf. -/
def LTree.watToks {n : Nat} (t : Silmaril.Wasm.IntType) : LTree n → List SExp
  | .local k => [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))]
  | .bin o a b => a.watToks t ++ b.watToks t ++ [.atom (.sym (opKeyword t o))]

/-- A write's WAT tokens: the tree's, then `local.set $x_k`. -/
def lwToks {m : Nat} (t : Silmaril.Wasm.IntType) (w : Nat × LTree m) : List SExp :=
  w.2.watToks t ++ [.atom (.sym "local.set"), .atom (.id (Convert.localName w.1))]

/-- The body's WAT tokens. -/
def lToks (f : LFn) : List SExp :=
  (f.ws.map fun w => (w.1.val, w.2)).flatMap (lwToks f.t) ++ f.e.watToks f.t

/-- The body's Core code. -/
def lBodyCode (f : LFn) : List Silmaril.Wasm.Instr :=
  (f.ws.map fun w => (w.1.val, w.2)).flatMap
    (fun w => w.2.code f.t ++ [.localSet ⟨Convert.idx w.1⟩]) ++ f.e.code f.t

end Silmaril.Wasm.Wax.Full.Decompile.Param
