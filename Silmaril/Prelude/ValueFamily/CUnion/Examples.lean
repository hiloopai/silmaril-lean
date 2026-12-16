module

import Silmaril.Prelude.ValueFamily.CUnion.Reflect
import Silmaril.Prelude.ValueFamily.CUnion.Thms
import Silmaril.Prelude.CReflect.Projection

/-! Semantic identity even when the C representations coincide. -/

namespace Silmaril.ValueFamily.CUnion.Examples

open ScalarABI CReflect

private abbrev abi := Target.x86_64SysV

private inductive Reading
private instance : Family Reading := ⟨Fin 2, fun _ => UInt32⟩
private instance : Ordered Reading := ⟨2, id, id, fun _ => rfl, fun _ => rfl⟩
private instance : Labels Reading := ⟨fun t => if t.val = 0 then some "minimum" else none⟩
private instance : FieldLayouts abi Reading := ⟨fun _ => inferInstanceAs (HasLayoutIn abi UInt32)⟩
private instance : FieldTrees abi Reading CScalar := ⟨fun _ => inferInstanceAs (HasLayoutTreeIn abi UInt32 CScalar)⟩
private abbrev U := CUnion abi Reading
private abbrev lo : Tag Reading := (0 : Fin 2)
private abbrev hi : Tag Reading := (1 : Fin 2)

example : Coproduct U Reading := inferInstance
example : KnownArm U Reading := inferInstance
example (x : UInt32) : (inject Reading lo x : U) ≠ inject Reading hi x :=
  LawfulTag.disjoint (T := U) (F := Reading) (s := lo) (t := hi) (by decide) x x
example (x : UInt32) : KnownArm.recover? (F := Reading) hi (inject Reading lo x : U) = none := rfl
example (x : UInt32) : KnownArm.recover? (F := Reading) hi (inject Reading hi x : U) = some x := rfl
example (x : UInt32) : (inject Reading lo x : U).value = (inject Reading hi x : U).value := rfl
example (x : UInt32) (read : UInt32 → Tag Reading) :
    ¬ (read (inject Reading lo x : U).value = lo ∧ read (inject Reading hi x : U).value = hi) :=
  fun h => (by decide : lo ≠ hi) (h.1.symm.trans h.2)
example : (bindingOf U).tag? = none := rfl
example : ((bindingOf U).variant? lo).map (·.node) = ((bindingOf U).variant? hi).map (·.node) := rfl
example : (layoutOf U).toPair = (4, 4) := by decide +kernel
example : (layoutOf (CUnion abi Reading true)).toPair = (4, 1) := by decide +kernel
example : CTypeLike U CScalar := inferInstance
example : SlotMap Reading (shapeOf U).variants := inferInstance

-- A physical tag requires both a code table and a layout for its code type.
example : True := by
  fail_if_success have : HasLayout (TaggedUnion abi Reading UInt8) := inferInstance
  fail_if_success have : HasLayoutIn Target.i386SysV U := inferInstance
  fail_if_success have : HasLayoutRep U := inferInstance
  fail_if_success have : GetTag ByteArray Reading := inferInstance
  trivial

private instance : StoredTags Reading UInt8 :=
  ⟨.ofList [42, 7] (by decide)⟩
private abbrev T := TaggedUnion abi Reading UInt8

example : LayoutIso U T := inferInstance
example : LayoutIso T U := inferInstance
example : KnownArm T Reading := inferInstance
example : CTypeLike T CScalar := inferInstance
example : SlotMap Reading (shapeOf T).variants := inferInstance
example : (inject Reading hi (12 : UInt32) : T).code = 7 := rfl
example : StoredTags.decode? Reading UInt8 42 = some lo := by decide +kernel
example : StoredTags.decode? Reading UInt8 0 = none := by decide +kernel
example : (layoutOf T).toPair = (8, 4) := by decide +kernel
example : TaggedUnion.payloadOffset abi Reading UInt8 = 4 := by decide +kernel
example : TaggedUnion.tagOffset abi Reading UInt8 true = 0 := by decide +kernel
example : (layoutOf (TaggedUnion abi Reading UInt8 true)).toPair = (5, 1) := by decide +kernel
example : (layoutOf (TaggedUnion abi Reading UInt8 false true)).toPair = (5, 1) := by decide +kernel
example : TaggedUnion.payloadOffset abi Reading UInt8 true = 1 := by decide +kernel
example : (((bindingOf T).variant? hi).map (·.offset)) = some 4 := by decide +kernel
example : ((bindingOf T).tag?.map (·.offset)) = some 0 := by decide +kernel

-- A second key shares the tags without sharing types, labels or code tables.
private inductive External
private instance : Family External := ⟨Fin 2, fun _ => String⟩
private instance : Ordered External := ⟨2, id, id, fun _ => rfl, fun _ => rfl⟩
private instance : StoredTags Reading (Fin 2) := ⟨⟨id, fun _ _ h => h⟩⟩

example : (inject External lo "low" : CUnion abi External).value = "low" := rfl
example : True := by
  fail_if_success have : StoredTags External UInt8 := inferInstance
  fail_if_success have : HasLayout (CUnion abi External) := inferInstance
  fail_if_success have : HasLayoutIn abi (TaggedUnion abi Reading (Fin 2)) := inferInstance
  trivial

-- Value descriptors can reuse the same tag vocabulary at different widths.
private inductive Format where | small | large

private instance : FamilyClass Format where
  Tag _ := Fin 2
  type d _ := match d with | .small => UInt8 | .large => UInt64

private instance : OrderedFamilyClass Format :=
  ⟨fun _ => ⟨2, id, id, fun _ => rfl, fun _ => rfl⟩⟩

private instance (d : Format) : FieldLayouts abi d := match d with
  | .small => ⟨fun _ => inferInstanceAs (HasLayoutIn abi UInt8)⟩
  | .large => ⟨fun _ => inferInstanceAs (HasLayoutIn abi UInt64)⟩

private instance : StoredTags Format.small UInt8 := ⟨.ofList [31, 2] (by decide)⟩

example : (layoutOf (CUnion abi Format.small)).size = 1 := by decide +kernel
example : (layoutOf (CUnion abi Format.large)).size = 8 := by decide +kernel
example : (layoutOf (TaggedUnion abi Format.small UInt8)).size = 2 := by decide +kernel
example : (inject Format.small hi (23 : UInt8) : TaggedUnion abi Format.small UInt8).code = 2 := rfl
example : True := by
  fail_if_success have : StoredTags Format.large UInt8 := inferInstance
  fail_if_success have : HasLayout (TaggedUnion abi Format.large UInt8) := inferInstance
  trivial

end Silmaril.ValueFamily.CUnion.Examples
