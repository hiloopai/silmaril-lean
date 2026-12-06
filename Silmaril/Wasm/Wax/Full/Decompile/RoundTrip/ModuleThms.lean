module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip.Module

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

abbrev singleI32Const_typeField : Located (ModuleField Loc) :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_typeField

abbrev singleI32Const_funcField : Located (ModuleField Loc) :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_funcField

abbrev singleI32Const_decompiled : Module Loc :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompiled

theorem singleI32Const_funcField_eq :
    match singleI32Const.funcs with
    | [f] =>
        Convert.funcField singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_funcField_eq

theorem singleI32Const_decompile_of_input {v}
    (h : Input.ofModule singleI32Const = .ok v) :
    Convert.decompile singleI32Const = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompile_of_input h

theorem singleI32Const_decompile :
    ∃ v, Input.ofModule singleI32Const = .ok v ∧
      Convert.decompile singleI32Const = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompile

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
