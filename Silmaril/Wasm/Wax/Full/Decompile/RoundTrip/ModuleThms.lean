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

theorem singleI32Const_typeField_eq :
    match singleI32Const.types with
    | [r] => Convert.typeField 0 r = .ok singleI32Const_typeField
    | _ => False :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_typeField_eq

theorem singleI32Const_export_order :
    Convert.loweredExports singleI32Const 0 0 = singleI32Const.exports :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_export_order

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

theorem singleI32Const_decompile_of_input {v}
    (h : Input.ofModule singleI32Const = .ok v) :
    Convert.decompile singleI32Const = .ok singleI32Const_decompiled :=
  Proofs.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_decompile_of_input h

theorem singleI32Const_decompile :
    ∃ v, Input.ofModule singleI32Const = .ok v ∧
      Convert.decompile singleI32Const = .ok singleI32Const_decompiled := by
  obtain ⟨v, h⟩ := singleI32Const_input_ok
  exact ⟨v, h, singleI32Const_decompile_of_input h⟩

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
