module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.FoldTree

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Fold

abbrev singleI32Const_foldTree : Term :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldTree

theorem singleI32Const_foldFunc_tree :
    ∃ C f, Stack.moduleContext? singleI32Const = some C ∧
      singleI32Const.funcs = [f] ∧
      Stack.foldFunc? C f = some [singleI32Const_foldTree] :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldFunc_tree

theorem singleI32Const_foldModule_tree :
    Stack.foldModule? singleI32Const = some [[singleI32Const_foldTree]] :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
