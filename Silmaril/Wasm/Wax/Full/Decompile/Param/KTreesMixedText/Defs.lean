module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs

/-! # A mixed flat/folded text spelling of the multi-function `KTree` module

`ktreesMixedWatText P fs` is a **string**: the text of `ktreesWatText fs` with each function body
written on one line at depth `1`, spelled by its plan `P f : KMix f.2`:
* a folded subtree is its folded text `KTree.foldedText`;
* a flat node is its operands' spellings, then its flat words `kWords`, separated by single
  spaces.

The type and function head lines are exactly those of `ktreesWatText`, and the export name is
quoted the same way (`Escape.quote`). The plan assignment `P` is indexed by the `KFn` value. Wax
prints bodies flat, one instruction per line; this spelling is a specification-level input.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A plan's body text. -/
def KMix.text {t : Silmaril.Wasm.IntType} : {c : KTree t} → KMix c → String
  | _, .fold c => c.foldedText
  | _, .param k => flatText (kWords (KTree.param (t := t) k).tnode)
  | _, .lit b => flatText (kWords (KTree.lit (t := t) b).tnode)
  | _, .bin o ma mb => ma.text ++ " " ++ mb.text ++ " " ++ flatText (kWords (.binOp (tnum t o)))
  | _, .call j ma mb => ma.text ++ " " ++ mb.text ++ " " ++ flatText (kWords (tcall j))

/-- Function `i`'s lines with a mixed body: the flat head lines, the body on one line, `)`. -/
def kFnMixedLines (P : (f : KFn) → KMix f.2) (i : Nat) (f : KFn) (name : String) :
    List Wat.Line :=
  Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
      ((kTypeUse f.1).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
    (Wat.sigItems (kTypeUse f.1)) ++
  Wat.fillLines 1 [] ++ [⟨1, (P f).text⟩, ⟨0, ")"⟩]

/-- All lines of the mixed text. -/
def ktreesMixedWatLines (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : List Wat.Line :=
  kTypeLines .i32 ++ kTypeLines .i64 ++ fs.zipIdx.flatMap fun (p, i) => kFnMixedLines P i p.2 p.1

/-- The mixed text: every line followed by a newline. -/
def ktreesMixedWatText (P : (f : KFn) → KMix f.2) (fs : List (String × KFn)) : String :=
  String.join ((ktreesMixedWatLines P fs).map fun l => l.render ++ "\n")

end Silmaril.Wasm.Wax.Full.Decompile.Param
