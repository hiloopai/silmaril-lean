module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeEncode.Defs

@[expose] public section

/-! # The shared `if` model as an `XTrees` function, for the Wasm binary encoder

`iFnX c a b` is the shared all-`i32` `if` model's one function as an `XTrees` function: the
signature `(i32, i32) → i32`, no declared locals or writes, and the body
`ite i32 (c.toX) (a.toX) (b.toX)`. Here `BTree.toX` is `BTreeEncode`'s embedding, used
read-only. `iEncBound c a b` is a **sufficient upper bound** on its code-section size, as used by
the encoder lane's guard (`xModCodeBound`). It is not necessarily the actual encoded size. It is
the sum of:
* the three trees' `encBound`s;
* `4` for the `if` (`0x04`, its one-byte block type, `0x05`, `0x0B`);
* `16` for the function and section framing, as in `BTreeEncode`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The model's function as an `XTrees` function. -/
def iFnX (c a b : BTree) : XFnL :=
  ⟨([.int .i32, .int .i32], .int .i32), [], [],
    .ite (.int .i32) (c.toX .i32) (a.toX .i32) (b.toX .i32)⟩

/-- A sufficient upper bound on the model's code-section size (not necessarily the actual size). -/
def iEncBound (c a b : BTree) : Nat := c.encBound + a.encBound + b.encBound + 20

end Silmaril.Wasm.Wax.Full.Decompile.Param
