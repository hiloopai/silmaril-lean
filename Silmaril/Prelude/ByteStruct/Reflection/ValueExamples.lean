module

import Silmaril.Prelude.ByteStruct.Reflection.Examples
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.ValueFamily.Layout

/-! # Value reflection for C records

The field family carries names, declaration order and payload types. Value
operations need no ABI or codecs, including on abstract specializations.
Import `ValueFamily.Layout` to query an existing C binding by the same tags. -/

namespace Silmaril.ByteStruct.Reflection.ValueExamples
open ValueFamily PrivateImport Examples ScalarABI

def readAt {K T : Type} [FamilyClass K] [OrderedFamilyClass K] [LabelsFamilyClass K]
    (key : K) [GetField T key] (i : Fin (Ordered.count key)) (x : T) : El key (fromFin key i) :=
  getField key (fromFin key i) x

example (T : Type) (b : Box T) : readAt (Box.FieldFamily T) Box.field.item b = b.item := rfl

-- The generator was a private import at the declaration site.
example (T : Type) : El (Box.FieldFamily T) Box.FieldTag.item = T := rfl
example (T : Type) : ProjectFieldTo (Box T) (Box.FieldFamily T) Box.FieldTag.item T :=
  inferInstance
example (T : Type) (x : Box T) :
    projectField (Box.FieldFamily T) Box.FieldTag.item x = x.item := rfl
example (T : Type) : PartialProduct (Box T) (Box.FieldFamily T) := inferInstance
example (T : Type) : Named (Box.FieldFamily T) := Box.fieldsNamed
example (T : Type) [Inhabited T] :
    cNameOf (PreNamed.FieldFamily T) = .struct (.named "original") none := rfl
#check_failure (inferInstance : HasCName (PreNamed UInt16))
example : Intersection Sealed Sealed.FieldFamily := inferInstance
#check_failure (inferInstance : Product Sealed Sealed.FieldFamily)

@[c_struct c_typedef="Span" tags=Columns packed c_tag="span"]
structure Span (T : Type) where
  first : T
  «last.value» : T
  valid : first = first

abbrev F (T : Type) := Span.FieldFamily T

example (T : Type) : cNameOf (F T) = .struct (.named "span") (some "Span") := rfl
example (T : Type) : CName.Agrees (Span T) (F T) := inferInstance
#check_failure (inferInstance : HasCName (Box UInt8))
#check_failure (inferInstance : HasCName (Box.FieldFamily UInt8))

@[c_struct layout=Target.win64 c_anonymous c_typedef="Mode"]
structure Mode where
  bits : UInt32

example : cNameOf Mode.FieldFamily = .struct .anonymous (some "Mode") := rfl
example : cNameOf Sealed = .struct .unknown (some "OpaqueCode") := rfl
example : CName.Agrees Sealed Sealed.FieldFamily := inferInstance

example (T : Type) : Struct (Span T) (F T) := inferInstance
example (T : Type) : Ordered.count (F T) = 2 := rfl
example (T : Type) : Cardinality.count (F T) = 2 := rfl
example (T : Type) : Positional.count (F T) = 2 := rfl
example (T : Type) (t : Span.Columns) : El (F T) t = T := Span.fieldTypes_eq t
#check_failure Checked.fieldTypes_eq
example : Span.fieldIndex .«last.value» = Span.field.«last.value» := rfl
example : Span.fieldAt Span.field.first = .first := rfl
example (t : Span.Columns) : Span.fieldAt (Span.fieldIndex t) = t := Span.fieldAt_index t
example (i : Fin 2) : Span.fieldIndex (Span.fieldAt i) = i := Span.fieldIndex_at i
example (T : Type) : label? (F T) Span.Columns.«last.value» = some "«last.value»" := rfl
def firstName : NameRef (F UInt32) "first" where
  tag := Span.Columns.first
  named := rfl
  unique t h := by cases t <;> first | rfl | contradiction

example (i : Fin 2) : label? (F UInt32) (Span.fieldAt i) = some "first" ↔ i = Span.field.first :=
  firstName.ordinal_iff (F UInt32) i

example : Span.Columns.first ≠ .«last.value» := by decide +kernel
#check_failure Span.FieldTag
#check_failure Span.Columns.valid

example (T : Type) (x : Span T) : Product.assemble (fields (F T) x) = x :=
  Product.assemble_project x
example (T : Type) (xs : Tuple (F T)) (t : Span.Columns) :
    project (F T) t (Product.assemble xs : Span T) = xs t :=
  Product.project_assemble xs t

example (x : Span (Box UInt32)) :
    project (T := Box UInt32) (Box.FieldFamily UInt32) Box.FieldTag.item
      (project (F (Box UInt32)) Span.Columns.first x) = x.first.item := rfl

-- A stored proof of a nonzero field rules out some complete tuples.
example (T : Type) : Intersection (Checked T) (Checked.FieldFamily T) := inferInstance
#check_failure Checked.FieldTag.nonzero
#check_failure (inferInstance : Product (Checked UInt8) (Checked.FieldFamily UInt8))
#check_failure (inferInstance : PartialProduct (Checked UInt8) (Checked.FieldFamily UInt8))

@[c_struct]
private structure Empty : Type
example (t : Empty.FieldTag) : False := by cases t
example : Product Empty Empty.FieldFamily := inferInstance
example : Product Witness Witness.FieldFamily := inferInstance

-- The singleton alternative and the original slots use the same table.
example (T : Type) : SlotMap (F T) (CReflect.StructLike.fields (Span T)) := inferInstance
example (T : Type) : SlotMap (F T) ((CReflect.shapeOf (Span T)).fields (0 : Fin 1)) :=
  inferInstance

example : (SlotMap.field (F UInt32) (CReflect.bindingOf (Span UInt32)) (0 : Fin 1)
    Span.Columns.«last.value»).offset = 4 := by decide +kernel

example {A : Type} (abi : A) [ABI.Aligned abi CScalar] (t : Entry.FieldTag) :
    (SlotMap.provider Entry.FieldFamily (CReflect.bindingIn abi Entry) (0 : Fin 1)
      (CReflect.CTypeLikeIn.providers (abi := abi) (T := Entry)) t).matches
        (SlotMap.field Entry.FieldFamily (CReflect.bindingIn abi Entry) (0 : Fin 1) t).node :=
  SlotMap.provider_matches _ _ _ _ CReflect.CTypeLikeIn.agrees _

example : (SlotMap.field Wide.FieldFamily (CReflect.bindingOf Wide) (0 : Fin 1)
    Wide.FieldTag.second).offset = 16 := by decide +kernel

example : (SlotMap.field Wide.FieldFamily (CReflect.bindingIn Target.i386SysV Wide) (0 : Fin 1)
    Wide.FieldTag.second).offset = 8 := by decide +kernel

end Silmaril.ByteStruct.Reflection.ValueExamples
