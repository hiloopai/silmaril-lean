module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs

/-! # Function fields and documents with mixed flat/folded bodies

A plan assignment `P` gives every function `f` a spelling plan `P f : KMix f.2`, an admissible
partition in the sense of `KTreesMixed`:
* `kFnMixedTree P i f name` is function `i`'s field: the same head items as `kFnTree`, then the
  body `(P f).toks`;
* `ktreesMixedDoc P fs` is the document: both type fields, then every such field in index order.

`P := KMix.flat` gives the flat field. `P := KMix.fold` gives the folded field. These are
generated S-expressions; nothing here is about text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- Function `i`'s field with the body spelled by plan `P f`. -/
def kFnMixedTree (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) : SExp :=
  listOf (kFnHead i f name ++ (P f).toks)

/-- The document with every body spelled by its plan. -/
def ktreesMixedDoc (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : SExp :=
  doc (kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnMixedTree P i p.2 p.1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
