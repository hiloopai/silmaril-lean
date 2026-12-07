module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs

/-! # Wax's native `.plain` text of `ktreesLowered fs`

This is the exact text Wax's printer `Wat.renderModule .plain` writes for the multi-function
KTree model (`KTreesWatLayout.Thms`). It is built from the production line builders, field by
field:
* each type field `$t_k` gives `Wat.recLines 0` of its one entry (`kTypeLines`);
* each function `$f_i` gives its head lines: `func`, its id, its export `name` and
  `(type $t_k)`, then the signature through `Wat.funcHeadLines 0`, then its (empty) locals. After
  those come one line per body instruction at depth `1`, and the closing `)` (`kFnLines`).

A body instruction's line is `flatText (kWords i)`. These are the `FlatLineLex` words of
`local.get`, the integer constants and the binary operators, extended with `call $f_j`
(`kWords`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Flat words of a KTree body instruction: `straightWords`, extended with `call x`. -/
def kWords : Target.TInstr → List String
  | .call x => ["call", Wat.idx x]
  | i => straightWords i

/-- The type entry of width `t`. -/
def kTypeRec (t : Silmaril.Wasm.IntType) : Target.RecType Target.TIdx String :=
  #[(some (Convert.typeName (tyNum t)),
    { typ := .func { params := #[(none, tval t), (none, tval t)], results := #[tval t] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The function's type use: its width's type and the two-parameter signature. -/
def kTypeUse (t : Silmaril.Wasm.IntType) : Target.TTypeUse :=
  (some (.id (Convert.typeName (tyNum t))), some { params := #[(some (Convert.localName 0),
    tval t), (some (Convert.localName 1), tval t)], results := #[tval t] })

/-- The type field's lines. -/
def kTypeLines (t : Silmaril.Wasm.IntType) : List Wat.Line := Wat.recLines 0 (kTypeRec t)

/-- Function `i`'s lines: head, signature, locals, one line per body instruction, `)`. -/
def kFnLines (i : Nat) (f : KFn) (name : String) : List Wat.Line :=
  Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
      ((kTypeUse f.1).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
    (Wat.sigItems (kTypeUse f.1)) ++
  Wat.fillLines 1 [] ++
  f.2.tcode.map (fun ins => (⟨1, flatText (kWords ins)⟩ : Wat.Line)) ++ [⟨0, ")"⟩]

/-- All lines of the module. -/
def ktreesWatLines (fs : List (String × KFn)) : List Wat.Line :=
  kTypeLines .i32 ++ kTypeLines .i64 ++ fs.zipIdx.flatMap fun (p, i) => kFnLines i p.2 p.1

/-- The module text: every line followed by a newline, as `renderModule` joins them. -/
def ktreesWatText (fs : List (String × KFn)) : String :=
  String.join ((ktreesWatLines fs).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
