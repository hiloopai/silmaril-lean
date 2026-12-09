module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs

/-! # The identifier-form document of Wax's multi-function `.plain` text

`ktreesDoc fs` is the S-expression document the production reader `sexpWatFullExec? .core3`
returns for `ktreesWatText fs` (`KTreesWatLex.Thms`). It is in identifier form, exactly as Wax
prints it:
```
(type $t_0 (func (param i32 i32) (result i32)))
(type $t_1 (func (param i64 i64) (result i64)))
(func $f_i (export "name") (type $t_k) (param $x_0 T) (param $x_1 T) (result T) <body>)
…
```
* Each type field is `kTypeTree t`.
* Each function is `kFnTree i f name`. Its export is the string atom of exactly
  `name.toUTF8`'s bytes, whatever escapes the text used.
* Its body is the word atoms of its flat lines, `flatAtoms kWords f.2.tcode`. That includes
  `call $f_j` as the two atoms `call` and `$f_j`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The type field of width `t`. -/
def kTypeTree (t : Silmaril.Wasm.IntType) : SExp :=
  listOf [.atom (.sym "type"), .atom (.id (Convert.typeName (tyNum t))),
    listOf [.atom (.sym "func"),
      listOf [.atom (.sym "param"), .atom (.sym (typeWord t)), .atom (.sym (typeWord t))],
      listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]]

/-- Function `i`'s items before its body. -/
def kFnHead (i : Nat) (f : KFn) (name : String) : List SExp :=
  [.atom (.sym "func"), .atom (.id (Convert.funcName i)),
    listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)],
    listOf [.atom (.sym "type"), .atom (.id (Convert.typeName (tyNum f.1)))],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord f.1))],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)), .atom (.sym (typeWord f.1))],
    listOf [.atom (.sym "result"), .atom (.sym (typeWord f.1))]]

/-- Function `i`'s field. -/
def kFnTree (i : Nat) (f : KFn) (name : String) : SExp :=
  listOf (kFnHead i f name ++ flatAtoms kWords f.2.tcode)

/-- The document: both type fields, then every function in index order. -/
def ktreesDoc (fs : List (String × KFn)) : SExp :=
  doc (kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => kFnTree i p.2 p.1)

end Silmaril.Wasm.Wax.Full.Decompile.Param
