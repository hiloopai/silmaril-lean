module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.FoldTree

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Fold

abbrev singleI32Const_foldTree : Term :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldTree

theorem singleI32Const_foldModule_tree :
    Stack.foldModule? singleI32Const = some [[singleI32Const_foldTree]] :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
