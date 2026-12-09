module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Defs

@[expose] public section

/-! # The identifier-form tree of Wax's rendering of a lowered operator tree

`waxTree t e` is the S-expression document that the production WAT lexer reads from Wax's own
rendering `waxText t e`. It is in identifier form, exactly as Wax prints it, and is **not**
canonical Core WAT:
```
(type $t_0 (func (param T T) (result T)))
(func $f_0 (export "run") (type $t_0) (param $x_0 T) (param $x_1 T) (result T) <body>)
```
The body has two atoms for each `local.get $x_k` and one atom, Wax's printed mnemonic, for each
operator (`waxBody`). The export name `"run"` is the string atom of its bytes `[114, 117, 110]`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The keyword of an integer value type. -/
def typeWord : Silmaril.Wasm.IntType → String
  | .i32 => "i32"
  | .i64 => "i64"

/-- The atoms of one body instruction, as Wax prints it. -/
def instrAtoms : TInstr → List SExp
  | .localGet (.id n) => [.atom (.sym "local.get"), .atom (.id n)]
  | .binOp op => [.atom (.sym (Wat.binOp op))]
  | _ => []

/-- The body atoms of a tree. -/
def waxBody (t : Silmaril.Wasm.IntType) (e : OpTree) : List SExp :=
  (e.tcode t).flatMap instrAtoms

/-- The type field. -/
def waxTypeTree (t : Silmaril.Wasm.IntType) : SExp :=
  listOf [.atom (.sym "type"), .atom (.id "t_0"),
    listOf [.atom (.sym "func"),
      listOf [.atom (.sym "param"), .atom (.sym (typeWord t)), .atom (.sym (typeWord t))],
      listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]]

/-- The function field's items before its body. -/
def waxFuncHead (t : Silmaril.Wasm.IntType) : List SExp :=
  [.atom (.sym "func"), .atom (.id "f_0"),
    listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])],
    listOf [.atom (.sym "type"), .atom (.id "t_0")],
    listOf [.atom (.sym "param"), .atom (.id "x_0"), .atom (.sym (typeWord t))],
    listOf [.atom (.sym "param"), .atom (.id "x_1"), .atom (.sym (typeWord t))],
    listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]

/-- The identifier-form document of Wax's rendering. -/
def waxTree (t : Silmaril.Wasm.IntType) (e : OpTree) : SExp :=
  doc [waxTypeTree t, listOf (waxFuncHead t ++ waxBody t e)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
