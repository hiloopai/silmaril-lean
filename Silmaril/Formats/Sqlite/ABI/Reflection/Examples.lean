module

import Silmaril.Formats.Sqlite.ABI.Reflection.Thms
import Silmaril.Formats.Sqlite.ABI.Layout.Normal

/-! Catalogue-wide typed providers and concrete source declarations. -/

namespace Silmaril.SqliteABI.Reflection

open CReflect

variable {A : Type} (abi : A) [ABI.Aligned abi Atom]

example (r : Aggregate) : CTypeLikeIn abi (Object r) Atom := inferInstance
example (s : PublicStruct) : PointerMeta.Full (Stable.Struct s) Atom := inferInstance
example (s : InternalStruct) : PointerMeta.FullIn abi (V35401.Struct s) Atom := inferInstance
example (u : InternalUnion) : PointerMeta.Full (V35401.Union u) Atom := inferInstance
example (v : V35103.Variant) : PointerMeta.FullIn abi (Object v) Atom := inferInstance
example (v : V35300.Variant) : PointerMeta.Full (Object v) Atom := inferInstance
example (t : MethodTable) : CTypeLike (Object t) Atom := inferInstance
example (u : InternalUnion) : CTypeLike (Object (Member.embedded u)) Atom := inferInstance
example (u : InternalUnion) : PointerMeta.Full (Object (Member.embedded u)) Atom := inferInstance
example (s : PublicStruct) : (shapeOf (Stable.Struct s)).variants.count = 1 := rfl
example (u : InternalUnion) : (shapeOf (Object u)).variants.count = u.fields.length := rfl

example (h : Handle) : PointerDecl.target? (Stable.Pointer h) = some (Stable.Opaque h) := rfl
example (h : Handle) : PointerDecl.nullable? (Stable.Pointer h) = none := rfl
example (h : Handle) : pointerInfo (Stable.Opaque h) = .unknown := rfl
example : ¬ PointerFree (Stable.Opaque .stmt) := by decide +kernel
#check_failure (inferInstance : PointerFree (Stable.Opaque .stmt))
example : (Atom.ptr "unregistered *").pointee? = none := by decide +kernel
example : ¬ PointerFree (Object (Atom.ptr "unregistered *")) := by decide +kernel
#check_failure layoutOf (Stable.Opaque .stmt)
#check_failure shapeOf (Stable.Opaque .apiRoutines)
#check_failure Pointer.width (Stable.Pointer .stmt)
#check_failure PointerDecl.target? (Stable.Typedef .int64)

-- C field types are independent of the ABI and retain callback signatures.
example : ((membersOf PublicStruct.ioMethods).field ⟨1, by decide⟩).type =
    Object (Atom.callback "int (*)(sqlite3_file *)") := rfl
example : ((membersOf PublicStruct.indexInfo).field? "aConstraint").bind Field.pointee? =
    some (.publicStruct .indexConstraint) := by decide +kernel
example : (Atom.ptr "sqlite3_value **").pointee? = some (.atom Handle.value.pointer) := by
  decide +kernel

example : (((membersOf PublicStruct.ioMethods).field ⟨1, by decide⟩).pointer?).bind
    (fun p => p.target?) = some (FunctionType "int (*)(sqlite3_file *)") := rfl
example : (Field.atom (.ptr "unregistered *")).pointer?.isSome := rfl

-- The separate runtime carrier can point at this opaque type. Its width must fit.
example : PointerDefault (TypedPtr (Stable.Opaque .stmt)) := inferInstance
#check_failure (inferInstance : PointerIn ScalarABI.Target.i386SysV (TypedPtr (Stable.Opaque .stmt)))
example : PointerIn ScalarABI.Target.i386SysV (TypedPtr (Stable.Opaque .stmt) UInt32) := inferInstance

private abbrev mem := V35401.Struct .value
private abbrev memVariant : (shapeOf mem).variants.Index := ⟨0, by decide⟩

example : (PointerMeta.direct mem memVariant).map Fin.val = [1, 6, 9, 10] := by decide +kernel
example : (PointerMeta.indirect mem memVariant).map Fin.val = [0] := by decide +kernel
example : (PointerMeta.either mem memVariant).map Fin.val = [0, 1, 6, 9, 10] := by decide +kernel
example : PointerMeta.unknown mem memVariant = [] := by decide +kernel

example (s : PublicStruct) :
    (StructLike.fields (Stable.Struct s)).Index ≃ Fin s.fields.length :=
  (StructLike.fields (Stable.Struct s)).equivFin
example : ¬ PointerFree mem := by decide +kernel
example : PointerFree (Stable.Struct .snapshot) := inferInstance
example : PointerFree (V35401.Struct .walIndexHdr) := inferInstance
example : ((membersOf InternalStruct.walIndexHdr).field ⟨8, by decide⟩).type =
    Object (Member.array .unsignedInt 2) := rfl
example : ((membersOf InternalStruct.context).field ⟨9, by decide⟩).type =
    Object (Member.flex Handle.value.pointer) := rfl
example : pointerInfo (Object (Member.flex Handle.value.pointer)) = .free := rfl
example (n : Nat) :
    (InternalStruct.context.fields.get ⟨9, by decide⟩).2.payloadInfo n = .free ↔ n = 0 :=
  Member.valueTail_free_iff n
example (n : Nat) :
    (InternalStruct.hiddenIndexInfo.fields.get ⟨5, by decide⟩).2.payloadInfo (n + 1) =
      .indirect := rfl
example : pointerInfo (Object (Member.array .pointer 2)) = .indirect := rfl

-- A struct still has one source variant when an embedded union has many DNF choices.
example : (shapeOf V35401.VdbeOp).variants.count = 1 := rfl
example : ((membersOf V35103.InternalStruct.vdbeOp).field ⟨6, by decide⟩).type = V35004.P4 := rfl
example : ((membersOf V35304.InternalStruct.vdbeOp).field ⟨6, by decide⟩).type = V35300.P4 := rfl
example : ((membersOf V35401.InternalStruct.vdbeOp).field ⟨6, by decide⟩).type = V35401.P4 := rfl
example : (shapeOf V35103.P4).variants.count = 15 ∧ (shapeOf V35304.P4).variants.count = 16 ∧
    (shapeOf V35401.P4).variants.count = 14 := by decide +kernel
example : (membersOf V35103.InternalUnion.p4).index? "pIdx" = none := by decide +kernel
example : (membersOf V35401.InternalUnion.p4).index? "pI64" = none := by decide +kernel
example : (membersOf V35304.InternalUnion.p4).slots.type ⟨3, by decide⟩ =
    Object (Atom.ptr "i64 *") := rfl
example : (membersOf V35401.InternalUnion.p4).slots.type ⟨3, by decide⟩ =
    Object (Atom.ptr "FuncDef *") := rfl

example : bindingOf V35004.P4 = bindingOf V35103.P4 := rfl
example : bindingIn abi V35304.VdbeOp = bindingIn abi V35300.VdbeOp := rfl
example : bindingIn abi V35304.Backup = bindingIn abi V35401.Backup := rfl
example : (membersOf V35300.InternalStruct.backup).index? "zDestDb" = none := by decide +kernel
example : ((membersOf V35304.InternalStruct.backup).field? "zDestDb").bind Field.pointee? =
    some (.atom (.scalar .char)) := by decide +kernel

example : PointerMeta.nominal? V35401.VdbeOp (0 : Fin 1) = none := rfl
example : PointerMeta.nominal? V35401.P4 (0 : Fin 14) = some .free := rfl
example : PointerMeta.nominal? V35304.P4 (3 : Fin 16) = some .direct := rfl

private abbrev links := V35401.Union .funcLinks

-- Dropping either source of evidence cannot certify the overlapping pointer arms.
example :
    letI : PointerMeta.ArmInfo links := ⟨fun _ => some ⟨.free⟩⟩
    pointerInfo links = .indirect ∧ ¬ PointerMeta.Full links Atom := by decide +kernel
example :
    letI : PointerMeta.ArmInfo links := .grouped links
    ¬ PointerMeta.Full links Atom := by decide +kernel
example :
    letI : PointerMeta.Children links := ⟨fun _ _ => ⟨.free⟩, .payloads⟩
    PointerMeta.eitherPaths links = [] ∧ pointerInfo links = .indirect ∧
      ¬ PointerMeta.Full links Atom := by decide +kernel

example : (PointerMeta.directPaths V35401.P4).map (fun x =>
    (shapeOf V35401.P4).variants.name x.1) =
    ["p", "z", "pFunc", "pCtx", "pColl", "pMem", "pVtab", "pKeyInfo", "ai", "pProgram",
     "pTab", "pSubrtnSig", "pIdx"] := by decide +kernel

example (i : Fin InternalUnion.p4.fields.length) :
    ((group InternalUnion.p4 (ABI.field abi)).project i).offset = 0 :=
  CReflect.Group.union_offset _ _
example : (bindingIn abi V35401.VdbeOp).flatten.layout = layoutIn abi V35401.VdbeOp := rfl
#check_failure conjOf V35401.VdbeOp

private def wide (a : Atom) : Layout :=
  if a = .ptr "i64 *" then ⟨32, 32, by decide⟩ else ABI.field sysv a

example : ((group V35304.InternalStruct.vdbeOp (ABI.field wide)).project ⟨6, by decide⟩).offset =
    32 := by decide +kernel
example : ((group V35401.InternalStruct.vdbeOp (ABI.field wide)).project ⟨6, by decide⟩).offset =
    16 := by decide +kernel
example : CTypeLikeIn (forTarget Target.clang64) mem Atom := inferInstance
example : PointerMeta.FullIn (forTarget Target.gcc32) mem Atom := inferInstance

end Silmaril.SqliteABI.Reflection
