module

import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Thms
import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Pointers

open Silmaril CReflect Formats.Sqlite.Wal

private def source : Header := ⟨walMagic, formatVersion, 65536, 0, 3, 5, 17, 19⟩

example : (StructLike.fields Header).type (2 : Fin 7) = Nat := rfl
example : (StructLike.fields Header).type (6 : Fin 7) = Checksum := rfl
example : (StructLike.fields Header.Checked).count = 8 := rfl
example : (source.check?.map fun h => h.getField .pageSize) = some 65536 := by decide +kernel
example : (source.check?.map fun h => h.getField .checksum2) = some 19 := by decide +kernel
example : (Header.check? { source with pageSize := 2^32 }).isNone := by decide +kernel
example : (Header.check? { source with pageSize := 2^32 - 1 }).isSome := by decide +kernel

example : True := by
  fail_if_success have : HasLayout Header := inferInstance
  trivial

example : PointerFree Header.Checked := inferInstance
example : PointerMeta.Full Header.Checked ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi Header.Checked ScalarABI.CScalar :=
  inferInstance
