module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeLowerBody.Thms

@[expose] public section

/-! # Production lowering of a top-level result-valued `if`

The companion theorem composes the existing `BTree.LowTyped` lowering result for an `i32`
condition and two singleton branch bodies through the production control lane. The shared
`IteTopWat` model is consumed only by its final corollary.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

end Silmaril.Wasm.Wax.Full.Decompile.Param
