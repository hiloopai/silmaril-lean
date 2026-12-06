module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

def singleI32Const_typeField : Located (ModuleField Loc) :=
  Convert.L (.type_ [Convert.L (Convert.ident "t_0", {
    typ := .func ⟨[], [.i32]⟩
    supertype := none
    final := true
    descriptor := none
    describes := none
  })])

def singleI32Const_funcField : Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident "f_0") (some (Convert.ident "t_0"))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.intLit .i32 (BitVec.ofNat 32 7)])
    [Convert.stringAttr "export" "run"])

def singleI32Const_decompiled : Module Loc :=
  [singleI32Const_typeField, singleI32Const_funcField]

theorem singleI32Const_funcField_eq :
    match RoundTrip.singleI32Const.funcs with
    | [f] =>
        Convert.funcField RoundTrip.singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False := by
  rfl

theorem singleI32Const_decompile_of_input {v} 
    (h : Input.ofModule RoundTrip.singleI32Const = .ok v) :
    Convert.decompile RoundTrip.singleI32Const = .ok singleI32Const_decompiled := by
  unfold Convert.decompile
  rw [h]
  rw [Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree]
  rfl

theorem singleI32Const_decompile :
    ∃ v, Input.ofModule RoundTrip.singleI32Const = .ok v ∧
      Convert.decompile RoundTrip.singleI32Const = .ok singleI32Const_decompiled := by
  obtain ⟨v, h⟩ := singleI32Const_input_ok
  exact ⟨v, h, singleI32Const_decompile_of_input h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
