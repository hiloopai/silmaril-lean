module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs

/-! # The folded spelling of a `KTree` body

`KTree.ftree` is the folded tree of a `KTree`. Each node holds the same instruction its flat
spelling `KTree.srcToks` holds:
* `(local.get $x_k)`;
* `(t.const spelling)`;
* `(op a b)`;
* `(call $f_j a b)`.

Wax prints bodies flat. This folded spelling is a specification-level input, not Wax output.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The folded tree of a `KTree`. -/
def KTree.ftree {t : Silmaril.Wasm.IntType} : KTree t → FTree
  | .param k => .node "local.get" [.atom (.id (Convert.localName k.val))]
      (.localGet ⟨⟨k.val, by omega⟩⟩) []
  | .lit b => .node (constKw t) [.atom (.sym (Literal.intSpelling b))] (.intConst t b) []
  | .bin o a b => .node (opKeyword t o) [] (.intBinOp t o) [a.ftree, b.ftree]
  | .call j a b => .node "call" [.atom (.id (Convert.funcName j))] (.call ⟨Convert.idx j⟩)
      [a.ftree, b.ftree]

end Silmaril.Wasm.Wax.Full.Decompile.Param
