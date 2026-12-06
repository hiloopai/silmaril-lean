module

public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # The open parse-back obligation for the constant-tree family

`Task.parseCTree t c` is the parse premise of the constant-tree pipeline. Every token array whose
kinds are `LexInt.ctreeModKinds t c` parses, by production `parseTokens`, to a module equal to
`ctreeAst t c` up to locations. `ctreeModKinds` is the lexer lane's token model of the rendered
module (#8693).

* It is the constant-tree analogue of the proved `parseTokens_treeKinds_sameUpToLoc`.
  `CTreePipeline.Thms` proves that it holds on the constant-free trees (`parseCTree_toC`).
* It is not proved for constant leaves. That parse-back belongs to the parser lane.
* It is success-only: it says nothing about failures or their messages.

The other open premise of the pipeline is `Task.lowerCTree` (`CTreeLower.Defs`), owned by the
lowering lane. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Open obligation (parser lane).** Every token array with the kinds of the rendered
constant-tree module parses to `ctreeAst t c` up to locations. -/
def Task.parseCTree (t : Silmaril.Wasm.IntType) (c : CTree t) : Prop :=
  ∀ ts : Array LToken, ts.toList.map (·.tok) = LexInt.ctreeModKinds t c →
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ctreeAst t c)

end Silmaril.Wasm.Wax.Full.Decompile.Param
