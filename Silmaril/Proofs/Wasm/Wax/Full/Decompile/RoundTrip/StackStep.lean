module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Validation
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

theorem singleI32Const_step_arity :
    RoundTrip.singleI32Const_step_arity_check = true := by
  decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
