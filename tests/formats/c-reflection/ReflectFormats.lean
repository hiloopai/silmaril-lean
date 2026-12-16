module

import ReflectFixture
import Silmaril.Prelude.CEnum.Reflection.Pointer
import Silmaril.Prelude.LibC.Reflection.Thms
import Silmaril.Formats.Sqlite.ABI.Reflection.Thms
import Silmaril.Formats.Sqlite.ExtensionABI.Reflection.Thms
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers
import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Thms
import Silmaril.Formats.Sqlite.TableLeaf.Blob.Thms
import Silmaril.Formats.Sqlite.PageTree.Blob.Thms
import Silmaril.Elf.CAbi.Header.Reflect.Pointers
import Silmaril.Formats.Compression.Gzip.Wire.Defs
import Silmaril.Formats.Compression.Zlib.Native.Defs
import Silmaril.Formats.Tar.Wire.Defs
import Silmaril.Formats.Zip.Defs

open Silmaril SqliteABI CReflect
open Formats.Sqlite.File.Header (Raw)
open ScalarABI (CScalar Target)
namespace ReflectFormats

open ReflectFixture in
theorem imported (abi : Target) :
    PointerMeta.FullIn abi (Slot Packet) CScalar ∧
    PointerMeta.FullIn abi Payload CScalar ∧
    PointerMeta.FullIn abi Status.Tag CScalar :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem headers (f : Raw.Field) :
    Raw.Field.slots.fromFin (Raw.Field.slots.toFin f) = f ∧
    Raw.Field.slots.type .pageSize = Vector UInt8 2 ∧
    PointerFree Raw ∧ PointerFree Elf.CAbi.Header.Elf64_Ehdr :=
  ⟨Raw.Field.slots.from_to f, rfl, pointerFree _, pointerFree _⟩

theorem handle :
    PointerDecl.target? (Stable.Pointer .stmt) = some (Stable.Opaque .stmt) ∧
    PointerDecl.nullable? (Stable.Pointer .stmt) = none ∧
    pointerInfo (Stable.Opaque .stmt) = .unknown := by
  fail_if_success have := (inferInstance : Pointer (Stable.Pointer .stmt))
  fail_if_success have := bindingOf (Stable.Opaque .stmt)
  exact ⟨rfl, rfl, rfl⟩

theorem release :
    (StructLike.fields V35304.VdbeOp).type ⟨6, by decide⟩ = V35304.P4 ∧
    (StructLike.fields V35401.VdbeOp).type ⟨6, by decide⟩ = V35401.P4 ∧
    (shapeOf V35304.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "i64 *") ∧
    (shapeOf V35401.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "FuncDef *") :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem inventory {A : Type} (abi : A) [ABI.Aligned abi Atom] (t : ExtensionABI.Table) :
    PointerMeta.FullIn abi (Object t) Atom ∧ PointerMeta.Full V35401.VdbeOp Atom :=
  ⟨inferInstance, inferInstance⟩

theorem sqlitePointers (n : Nat) :
    PointerMeta.indirect V35401.VdbeOp (0 : Fin 1) = [⟨6, by decide⟩] ∧
    PointerFree (Object (Member.flex Handle.value.pointer)) ∧
    (Member.flex Handle.value.pointer).payloadInfo (n + 1) = .indirect :=
  ⟨rfl, inferInstance, rfl⟩

open Formats.Sqlite in
theorem preserved (p : Integrity.Overflow.Payload) (r : Record.Wire.RecordSnapshot)
    (enc : File.TextEncoding) (s : Snapshot (Record.Row.values? enc))
    (hr : Snapshot.readFrom? Record.Wire.record? p = some r)
    (hs : Snapshot.readFrom? (Record.Row.values? enc) r = some s) :
    Blob.bytes p = s.data :=
  (Snapshot.read?_eq_some.mp hr).trans (Snapshot.read?_eq_some.mp hs)

open Formats.Sqlite in
theorem leaf (c : TableLeaf.Cell) (r : Record.Wire.RecordSnapshot) (h : c.record? = some r) :
    Blob.bytes c.payloadView = r.data := by
  fail_if_success have := (inferInstance : Blob.Bytes TableLeaf.Cell)
  exact Snapshot.read?_eq_some.mp h

theorem linux (abi : Target) :
    PointerMeta.FullIn abi Raw CScalar ∧
    PointerFree LibC.Linux.FutexWaitv ∧
    PointerMeta.FullIn abi LibC.Mmsghdr CScalar ∧
    PointerMeta.indirect LibC.Mmsghdr (0 : Fin 1) = [LibC.Mmsghdr.field.msg_hdr] :=
  ⟨inferInstance, inferInstance, inferInstance, rfl⟩

open Formats.Compression

theorem compression :
    PointerFree Gzip.Wire.FixedHeader ∧
    PointerMeta.Full Zlib.Native.gz_header CScalar ∧
    PointerMeta.direct Zlib.Native.gz_header (0 : Fin 1) =
      [Zlib.Native.gz_header.field.extra, Zlib.Native.gz_header.field.name, Zlib.Native.gz_header.field.comment] ∧
    PointerFree Formats.Zip.LocalHeader ∧ PointerFree Formats.Tar.Wire.Block ∧
    PointerMeta.Full Formats.Tar.Wire.Block CScalar :=
  ⟨inferInstance, inferInstance, rfl, inferInstance, inferInstance, inferInstance⟩

theorem records :
    (layoutOf Gzip.Wire.FixedHeader).toPair = (10, 1) ∧
    (layoutOf Zlib.Native.gz_header).toPair = (80, 8) ∧
    (layoutOf Formats.Zip.LocalHeader).toPair = (30, 1) ∧
    (layoutOf Formats.Tar.Wire.Block).toPair = (512, 1) :=
  by decide +kernel

end ReflectFormats
