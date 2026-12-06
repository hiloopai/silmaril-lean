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

theorem singleI32Const_typeField_eq :
    match RoundTrip.singleI32Const.types with
    | [r] => Convert.typeField 0 r = .ok singleI32Const_typeField
    | _ => False := by
  rfl

theorem singleI32Const_export_order :
    Convert.loweredExports RoundTrip.singleI32Const 0 0 =
      RoundTrip.singleI32Const.exports := by
  rfl

theorem singleI32Const_funcTypeOf :
    Convert.funcTypeOf RoundTrip.singleI32Const ⟨⟨0, by decide⟩⟩ =
      .ok ⟨[], [Wasm.ValType.num (.int .i32)]⟩ := by
  simp [Convert.funcTypeOf, RoundTrip.singleI32Const, Wasm.Module.typeDefinitions,
    Idx.toNat, List.flatMap]
  rfl

theorem singleI32Const_funcField_eq :
    match RoundTrip.singleI32Const.funcs with
    | [f] =>
        Convert.funcField RoundTrip.singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False := by
  have hforest : Convert.forest RoundTrip.singleI32Const.typeDefinitions 1
      [singleI32Const_foldTree] = .ok ([Convert.intLit .i32 (BitVec.ofNat 32 7)], []) := by
    have h := RoundTrip.singleI32Const_convert_forest
    rw [RoundTrip.singleI32Const_foldModule_tree] at h
    exact h
  have hfuncs : RoundTrip.singleI32Const.funcs =
      [⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i32 (BitVec.ofNat 32 7)]⟩] := rfl
  rw [hfuncs]
  simp only [Convert.funcField, Wasm.Func.type, Wasm.Func.locals, singleI32Const_funcTypeOf,
    hforest]
  simp [RoundTrip.singleI32Const, Convert.funcType, Convert.valType, Convert.numType,
    Convert.exportAttrs, Convert.startAttrs, Convert.stringAttr, Convert.idx,
    singleI32Const_funcField, Convert.funcName, Convert.typeName, Convert.localName, Idx.toNat,
    bind, Except.bind, pure, Except.pure]
  have h0 : Nat.repr 0 = "0" := by
    rw [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (by decide)]
    simp only [show (0 : Nat) < 10 from by decide, ↓reduceIte, Nat.digitChar_eq_zero.2 rfl]
  have hf : toString "f_" ++ Nat.repr 0 = "f_0" := by rw [h0]; rfl
  have ht : toString "t_" ++ Nat.repr 0 = "t_0" := by rw [h0]; rfl
  rw [hf, ht]

theorem singleI32Const_decompile_of_input {v}
    (h : Input.ofModule RoundTrip.singleI32Const = .ok v) :
    Convert.decompile RoundTrip.singleI32Const = .ok singleI32Const_decompiled := by
  unfold Convert.decompile
  rw [h]
  rw [Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree]
  simp only [RoundTrip.singleI32Const, singleI32Const_typeField_eq,
    singleI32Const_funcField_eq, singleI32Const_export_order]

theorem singleI32Const_decompile :
    ∃ v, Input.ofModule RoundTrip.singleI32Const = .ok v ∧
      Convert.decompile RoundTrip.singleI32Const = .ok singleI32Const_decompiled := by
  obtain ⟨v, h⟩ := singleI32Const_input_ok
  exact ⟨v, h, singleI32Const_decompile_of_input h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
