module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Defs

@[expose] public section

/-! # Production checked elaboration of the constant global's initializer

The global initializer of `gConstAstAt b ls gl` is `intLitAt b lo lop li`. Production lowering
elaborates it with `elabCheckedWith C.cfg ⟨.i32, none⟩` from the empty state. In the module's
real context `C.cfg` is a registry configuration `Elab.configWith fr cd`. `Thms` proves that
elaboration for every `b`, `fr`, `cd`, environment and location. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The elaboration state after the initializer: one root cell `0`, settled to `i32`. -/
def gConstInitState : State := { store := { nodes := #[.root (.valtype ⟨.i32, none⟩)] } }

end Silmaril.Wasm.Wax.Full.Decompile.Param
