module

import Silmaril.Formats.Sqlite.File.Header.Reflect.Thms
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers

open Silmaril CReflect Formats.Sqlite.File.Header

example : (shapeOf Raw.Validated).variants.count = 1 := rfl
example : (StructLike.fields Raw).count = 23 := rfl
example : (StructLike.fields Raw.Validated).type .pageSize = Vector UInt8 2 := rfl
example : (StructLike.fields Raw).type .expansion = Vector UInt8 20 := rfl
example : (StructLike.fields Raw).name (Raw.Field.atPosition 22) = "sqliteVersion" := rfl
example : (layoutOf Raw.Validated).toPair = (100, 1) := rfl
example (h : Raw.Validated) (f : Raw.Field) : h.slot f = h.raw.slot f := rfl

-- The decoded value alone does not retain all 100 wire bytes.
example : True := by
  fail_if_success have : StructLike Formats.Sqlite.File.Header := inferInstance
  trivial

example : CTypeLike Raw ScalarABI.CScalar := inferInstance
example (a : ScalarABI.Target) : CTypeLikeIn a Raw.Validated ScalarABI.CScalar := inferInstance
example : PointerMeta.direct Raw (0 : Fin 1) = [] ∧ PointerMeta.indirect Raw (0 : Fin 1) = [] ∧
    PointerMeta.unknown Raw (0 : Fin 1) = [] := by decide +kernel
example : PointerMeta.either Raw.Validated (0 : Fin 1) = [] ∧ PointerMeta.unknown Raw.Validated (0 : Fin 1) = [] :=
  by decide +kernel

example : PointerFree Raw := inferInstance
example : PointerMeta.Full Raw ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi Raw ScalarABI.CScalar :=
  inferInstance

example : PointerFree Raw.Validated := inferInstance
example : PointerMeta.Full Raw.Validated ScalarABI.CScalar := inferInstance
example (abi : ScalarABI.Target) : PointerMeta.FullIn abi Raw.Validated ScalarABI.CScalar :=
  inferInstance
