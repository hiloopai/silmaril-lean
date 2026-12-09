module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs

/-! # A folded text spelling of the multi-function `KTree` module

`ktreesFoldedWatText fs` is a **string**: the text of `ktreesWatText fs` with each function body
written as one folded expression, on one line at depth `1`, instead of one line per
instruction:
```
(type $t_0 (func (param i32 i32) (result i32)))
(type $t_1 (func (param i64 i64) (result i64)))
(func $f_i (export "name") (type $t_k)
  (param $x_0 T) (param $x_1 T) (result T)
  (op (call $f_j (local.get $x_0) (T.const 7)) (local.get $x_1))
)
```
* The type lines and function head lines are exactly those of `ktreesWatText`.
* The export name is spelled by the same quoting (`Escape.quote`).
* Each node of the body is `(w… operand…)`. The words `w…` are exactly the flat printer's
  words `kWords` of the node's instruction (`KTree.tnode`).

Wax prints bodies flat, so this spelling is not Wax output. It is a specification-level input
for the production reader.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The lowered instruction of a tree's root node: the last instruction of `KTree.tcode`. -/
def KTree.tnode {t : Silmaril.Wasm.IntType} : KTree t → Target.TInstr
  | .param k => .localGet (.id (Convert.localName k.val))
  | .lit b => .const (tconst t b)
  | .bin o _ _ => .binOp (tnum t o)
  | .call j _ _ => tcall j

/-- The folded text of a tree: `(w… operand…)`, with the root's flat words `w…`. -/
def KTree.foldedText {t : Silmaril.Wasm.IntType} : KTree t → String
  | .param k => "(" ++ flatText (kWords (KTree.param (t := t) k).tnode) ++ ")"
  | .lit b => "(" ++ flatText (kWords (KTree.lit (t := t) b).tnode) ++ ")"
  | .bin o a b =>
    "(" ++ flatText (kWords (.binOp (tnum t o))) ++ " " ++ a.foldedText ++ " " ++
      b.foldedText ++ ")"
  | .call j a b =>
    "(" ++ flatText (kWords (tcall j)) ++ " " ++ a.foldedText ++ " " ++ b.foldedText ++ ")"

/-- Function `i`'s lines with a folded body: the flat head lines, the body on one line, `)`. -/
def kFnFoldedLines (i : Nat) (f : KFn) (name : String) : List Wat.Line :=
  Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
      ((kTypeUse f.1).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
    (Wat.sigItems (kTypeUse f.1)) ++
  Wat.fillLines 1 [] ++ [⟨1, f.2.foldedText⟩, ⟨0, ")"⟩]

/-- All lines of the folded text. -/
def ktreesFoldedWatLines (fs : List (String × KFn)) : List Wat.Line :=
  kTypeLines .i32 ++ kTypeLines .i64 ++ fs.zipIdx.flatMap fun (p, i) => kFnFoldedLines i p.2 p.1

/-- The folded text: every line followed by a newline. -/
def ktreesFoldedWatText (fs : List (String × KFn)) : String :=
  String.join ((ktreesFoldedWatLines fs).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
