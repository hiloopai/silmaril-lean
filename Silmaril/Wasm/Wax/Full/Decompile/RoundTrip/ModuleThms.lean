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

theorem singleI32Const_funcTypeOf :
    Convert.funcTypeOf singleI32Const ⟨⟨0, by decide⟩⟩ =
      .ok ⟨[], [Wasm.ValType.num (.int .i32)]⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_funcTypeOf

theorem singleI32Const_funcField_eq :
    match singleI32Const.funcs with
    | [f] =>
        Convert.funcField singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_funcField_eq

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
