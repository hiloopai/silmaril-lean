module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeLowerBody

@[expose] public section

/-! # Production typed-tree lowering of rotation-free `BTree` bodies

`lowerAt_bTree`: production `Lower.lowerAt` over the registered lanes (`lanesWith L`) turns any
`LowTyped` body of a tree `e` into exactly `btTcode t e`, the body of the explicit target
`btLowered t e` (`BTreeResolve`), and leaves the lowering state unchanged. The premises are:
* the fuel `n ≥ e.depth + 2`;
* any state that binds both parameter names to themselves.

There is **no premise on the typing's type remap**: the tree's code names no type.

* **Parameters and infix operators** take the steps of `KTreesLowerBody.lowerAt_lowTyped`.
* **Rotations** (`BTree.LowTyped.rot`, the method call `a.rotl(b)`) take the existing
  `KTreesLowerBody.lowerAt_rot`: the control lane declines the call, and the numeric-methods lane
  lowers the receiver and the argument, then emits `rotl` / `rotr` at the receiver's type.
* **A block** is owned by the control lane, which is first in `lanesWith`. Its declared result
  `[T]` gives the block type `T` (`blockTypeOf`, `blockType`). The body is lowered inside a
  pushed, then restored, label scope. So a typed block lowers to one unlabelled
  `block (result T)` around its body's code; it is not flattened into the surrounding code
  (`lowerAt_bTree_blk`).

`lowerWith_bTree` is the same at production fuel `Lower.dispatchFuel`, when
`e.depth + 2 ≤ Lower.dispatchFuel`.

**Not covered here.** That production elaboration returns a `LowTyped` body is the elaboration
lane's job (`Param/BTreeElab`). The located driver wrapper that discharges `Task.lowerBT` from
the two is kept separate. This is a structural claim about production lowering; it makes no
claim about semantics or bytes. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower

/-- **The traversal**: a `LowTyped` body lowers to `btTcode t e`, state unchanged, at every fuel
`n ≥ e.depth + 2`. -/
theorem lowerAt_bTree (L : GC.LEnv) (T : Typing) {t : Silmaril.Wasm.IntType} {e : BTree}
    {ti : TypedInstr} (hty : BTree.LowTyped T t e ti) (n : Nat) (hn : e.depth + 2 ≤ n)
    (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerAt (lanesWith L) n ti).run T).run st = .ok (btTcode t e, st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.lowerAt_bTree L T hty n hn st hloc

/-- The same at production fuel, through `lowerWith`. -/
theorem lowerWith_bTree (L : GC.LEnv) (T : Typing) {t : Silmaril.Wasm.IntType} {e : BTree}
    {ti : TypedInstr} (hty : BTree.LowTyped T t e ti) (hd : e.depth + 2 ≤ Lower.dispatchFuel)
    (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerWith (lanesWith L) ti).run T).run st = .ok (btTcode t e, st) :=
  lowerAt_bTree L T hty _ hd st hloc

/-- **A typed block lowers to one result-typed `block`**, not to its flat body. -/
theorem lowerAt_bTree_blk (L : GC.LEnv) (T : Typing) {t : Silmaril.Wasm.IntType} {e : BTree}
    {j : TypedInstr} (l : Loc) (a : Annot) (hj : BTree.LowTyped T t e j) (n : Nat)
    (hn : e.depth + 3 ≤ n) (st : LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ((lowerAt (lanesWith L) n
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j], l⟩) a {})).run T).run st =
      .ok ([.block none (some (.valType (tval t))) (btTcode t e)], st) :=
  lowerAt_bTree L T (.blk e j l a {} rfl hj) n (by simp only [BTree.depth]; omega) st hloc

end Silmaril.Wasm.Wax.Full.Decompile.Param
