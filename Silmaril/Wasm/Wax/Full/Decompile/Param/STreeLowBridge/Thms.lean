module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeLowBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeTypedLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWax.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowBridge

@[expose] public section

/-! # From elaboration's typed `STree` to the lowering contract `STree.LowTyped`

This joins the elaboration lane (`STreeElab`, #9784) to the lowering lane's contract
`STree.LowTyped` (`STreeTypedLower.Defs`, #9778), as `BTreeLowBridge` does for `BTree`.
* **Hints, via relocation**: `STree.noHints_of_reloc`. An instruction equal to `e.wax` up to
  locations (`relocInstr`) has empty hints at every node, because the decompiler emits none.
* **Typing, via `StoreInv`**: `STree.lowTyped_typedAt`. The typing `T` must satisfy three
  premises:
  * its store is `i32` from `base` on (`StoreInv`), as elaboration leaves it;
  * the cells `k … k + e.cells - 1` lie in that region (`base ≤ k`);
  * the cells lie within the store (`k + e.cells ≤ size`).

  Under those, `e.typedAt i k` is `LowTyped`: every operator's left operand is typed `i32`, every
  block and `if` is unlabelled with the declared value type `⟨[], [i32]⟩` and one instruction per
  body and branch, and every hint is empty.

No fuel is involved. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- Equality with `e.wax` up to locations gives empty hints at every node. -/
theorem STree.noHints_of_reloc (l : Loc) {e : STree} {i : Instr Loc} (hs : STree.Shaped e i)
    (h : relocInstr l i = relocInstr l e.wax) : e.NoHints i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowBridge.noHints_of_reloc l hs h

/-- **The bridge**: a shaped, hint-free tree typed from an `i32`-region is `LowTyped`. -/
theorem STree.lowTyped_typedAt (T : Typing) (base : Nat)
    (hi : StoreInv T.store base ⟨Convert.numType (.int .i32), none⟩) {e : STree} {i : Instr Loc}
    (hs : STree.Shaped e i) (hh : e.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + e.cells ≤ T.store.nodes.size) :
    STree.LowTyped T e (e.typedAt i k) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamSTreeLowBridge.lowTyped_typedAt T base hi hs hh k hbase
    hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
