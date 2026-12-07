module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs

/-! # The folded function fields and document of a `KTree` profile

* `kFnFoldedTree i f name` is function `i`'s field with its body in folded form: the same head
  items as `kFnTree`, then the single folded expression `f.2.ftree.sexp`.
* `ktreesFoldedDoc fs` is `ktreesDoc fs` with every function field folded.

It is a generated S-expression, not parsed text: Wax prints bodies flat. Nothing here is about
lexing a string.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- Function `i`'s field with a folded body. -/
def kFnFoldedTree (i : Nat) (f : KFn) (name : String) : SExp :=
  listOf (kFnHead i f name ++ [f.2.ftree.sexp])

/-- The document with folded function bodies: both type fields, then every function field. -/
def ktreesFoldedDoc (fs : List (String × KFn)) : SExp :=
  doc (kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnFoldedTree i p.2 p.1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
