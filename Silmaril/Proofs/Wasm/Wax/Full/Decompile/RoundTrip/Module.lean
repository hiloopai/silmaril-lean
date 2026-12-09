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

/-- `Nat.repr 0`, through the public `toDigits` equations (`Nat.repr` is not exposed). -/
theorem nat_repr_zero : Nat.repr 0 = "0" := by
  rw [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (by decide)]
  simp only [show (0 : Nat) < 10 from by decide, ↓reduceIte, Nat.digitChar_eq_zero.2 rfl]

theorem singleI32Const_types :
    RoundTrip.singleI32Const.types =
      [⟨[⟨true, [], .func ⟨[], [Wasm.ValType.num (.int .i32)]⟩⟩]⟩] := rfl

theorem singleI32Const_typeField_eq :
    match RoundTrip.singleI32Const.types with
    | [r] => Convert.typeField 0 r = .ok singleI32Const_typeField
    | _ => False := by
  rw [singleI32Const_types]
  simp [Convert.typeField, Convert.funcType, Convert.valType, Convert.numType, Convert.typeName,
    singleI32Const_typeField, bind, Except.bind, pure, Except.pure]
  have ht : toString "t_" ++ Nat.repr 0 = "t_0" := by rw [nat_repr_zero]; rfl
  rw [ht]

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
  have htype : Convert.typeField 0 ⟨[⟨true, [], .func ⟨[], [Wasm.ValType.num (.int .i32)]⟩⟩]⟩ =
      .ok singleI32Const_typeField := by
    have := singleI32Const_typeField_eq
    rw [singleI32Const_types] at this
    exact this
  have hfunc : Convert.funcField RoundTrip.singleI32Const 0
      ⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i32 (BitVec.ofNat 32 7)]⟩ [singleI32Const_foldTree] =
      .ok singleI32Const_funcField := singleI32Const_funcField_eq
  have hexports : (Convert.loweredExports RoundTrip.singleI32Const 0 0).map
      (fun e => (e.name, e.index)) =
      RoundTrip.singleI32Const.exports.map (fun e => (e.name, e.index)) := by
    rw [singleI32Const_export_order]
  have himports : RoundTrip.singleI32Const.imports = [] := rfl
  have hglobals : RoundTrip.singleI32Const.globals = [] := rfl
  have hfuncs : RoundTrip.singleI32Const.funcs =
      [⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i32 (BitVec.ofNat 32 7)]⟩] := rfl
  have hstart : RoundTrip.singleI32Const.start = none := rfl
  have hmem : RoundTrip.singleI32Const.memories = [] := rfl
  have htables : RoundTrip.singleI32Const.tables = [] := rfl
  have hdata : RoundTrip.singleI32Const.data = [] := rfl
  have helems : RoundTrip.singleI32Const.elems = [] := rfl
  have htags : RoundTrip.singleI32Const.tags = [] := rfl
  have hnfi : RoundTrip.singleI32Const.importedFunctions = [] := rfl
  unfold Convert.decompile
  rw [h, Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.singleI32Const_foldModule_tree]
  simp only [himports, hnfi, List.length_nil, List.filter_nil, hexports, singleI32Const_types,
    hglobals, hfuncs, hstart, hmem, htables, hdata, helems, htags]
  simp only [beq_self_eq_true, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons,
    List.zip_nil_right, List.mapM_cons, List.mapM_nil, List.foldlM_nil, List.isEmpty_nil,
    Bool.and_self, Nat.zero_add, htype, hfunc, bind, Except.bind, pure, Except.pure,
    List.nil_append, List.append_nil, List.cons_append]
  rfl

/-- The direct equation: the input witness is used internally. -/
theorem singleI32Const_decompile :
    Convert.decompile RoundTrip.singleI32Const = .ok singleI32Const_decompiled := by
  obtain ⟨_, h⟩ := singleI32Const_input_ok
  exact singleI32Const_decompile_of_input h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
