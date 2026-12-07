module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs

@[expose] public section

/-! # The document the production reader brackets Wax's declared-local `.plain` text into

`dDoc f` has two trees:
* the type field `(type $t_0 (func (param T T) (result T)))`;
* the function field. It holds the head items `func`, `$f_0`, `(export "run")`, `(type $t_0)`,
  `(param $x_0 T)`, `(param $x_1 T)` and `(result T)`, then one `(local $x_k T)` tree per
  declared local in order, then the word atoms of its flat body lines.

It does not depend on how the printer chunked the local items into lines.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The type field `$t_0 = (t, t) → t`. -/
def dTypeTree (t : Silmaril.Wasm.IntType) : SExp :=
  listOf [.atom (.sym "type"), .atom (.id "t_0"),
    listOf [.atom (.sym "func"),
      listOf [.atom (.sym "param"), .atom (.sym (typeWord t)), .atom (.sym (typeWord t))],
      listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]]

/-- The function field's items before its locals. -/
def dFnHead (t : Silmaril.Wasm.IntType) : List SExp :=
  [.atom (.sym "func"), .atom (.id "f_0"),
    listOf [.atom (.sym "export"), .atom (.str "run".toUTF8.data.toList)],
    listOf [.atom (.sym "type"), .atom (.id "t_0")],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)), .atom (.sym (typeWord t))],
    listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)), .atom (.sym (typeWord t))],
    listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]

/-- The declared local `x_k`'s tree. -/
def dLocalTree (t : Silmaril.Wasm.IntType) (k : Nat) : SExp :=
  listOf [.atom (.sym "local"), .atom (.id (Convert.localName k)), .atom (.sym (typeWord t))]

/-- The function field. -/
def dFnTree (f : DFn) : SExp :=
  listOf (dFnHead f.t ++ (List.range f.nl).map (fun j => dLocalTree f.t (2 + j)) ++
    flatAtoms dWords (dTcode f))

/-- The document. -/
def dDoc (f : DFn) : SExp := doc [dTypeTree f.t, dFnTree f]

end Silmaril.Wasm.Wax.Full.Decompile.Param
