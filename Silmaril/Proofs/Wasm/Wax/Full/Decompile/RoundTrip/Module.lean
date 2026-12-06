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

theorem singleI32Const_funcTypeOf :
    Convert.funcTypeOf RoundTrip.singleI32Const ⟨⟨0, by decide⟩⟩ =
      .ok ⟨[], [Wasm.ValType.num (.int .i32)]⟩ := by
  simp [Convert.funcTypeOf, RoundTrip.singleI32Const, Wasm.Module.typeDefinitions,
    RecType.types, Idx.toNat, List.flatMap]

theorem singleI32Const_funcField_eq :
    match RoundTrip.singleI32Const.funcs with
    | [f] =>
        Convert.funcField RoundTrip.singleI32Const 0 f
            [singleI32Const_foldTree] = .ok singleI32Const_funcField
    | _ => False := by
  simp only [RoundTrip.singleI32Const]
  rw [singleI32Const_funcTypeOf]
  simp only [Convert.funcField, Convert.funcType, Convert.valType, Convert.numType,
    Convert.forest, Convert.terms, Convert.term, Convert.assemble, Convert.node,
    Convert.intLit, Convert.mk, Convert.L, Convert.ident, Convert.noLoc,
    Convert.funcName, Convert.typeName, Convert.localName, Convert.exportAttrs,
    Convert.startAttrs, Convert.stringAttr, Convert.foldable, Convert.capacity,
    Convert.needsUnfoldable, Convert.hole, Convert.funcTypeAt, List.mapM, List.zipIdx,
    List.range, List.replicate, List.take, List.drop, List.flatMap, List.filter,
    List.any, List.contains, List.getD, List.getLast?, List.getElem?_eq_getElem,
    List.head?, List.zip, List.map, List.foldlM, Option.bind, Option.map, Except.bind,
    Except.pure, Except.map, Except.ok, BitVec.toInt, BitVec.toNat]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
