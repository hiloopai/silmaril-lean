module

public import Silmaril.Prelude.ValueFamily.CStruct.Thms
import Silmaril.Prelude.ValueFamily.Layout
public import Silmaril.Prelude.ValueFamily.CStruct.Pair

/-! # Two formats selected by one runtime descriptor -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct.Descriptors

open ScalarABI

inductive Format where
  | byte
  | words (n : Nat)

abbrev Format.count : Format → Nat
  | .byte => 1
  | .words n => n

abbrev Format.word : Format → Type
  | .byte => UInt8
  | .words _ => UInt32

instance : FamilyClass Format := ⟨fun fmt => Fin fmt.count, fun fmt _ => fmt.word⟩

instance : OrderedFamilyClass Format where
  ordered fmt := ⟨fmt.count, Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

instance : LabelsFamilyClass Format where
  labels _ := ⟨fun i => if i.val = 0 then some "low" else none⟩

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar] (fmt : Format)

instance : FieldLayouts abi fmt where
  atTag _ := match fmt with
    | .byte => inferInstanceAs (HasLayoutIn abi UInt8)
    | .words _ => inferInstanceAs (HasLayoutIn abi UInt32)

instance : FieldTrees abi fmt CScalar where
  atTag _ := match fmt with
    | .byte => inferInstanceAs (HasLayoutTreeIn abi UInt8 CScalar)
    | .words _ => inferInstanceAs (HasLayoutTreeIn abi UInt32 CScalar)

example : GetField (CStruct abi fmt) fmt := inferInstance
example (x : CStruct abi fmt) (i : Tag fmt) : getField fmt i x = x.get i := rfl

example : CReflect.CTypeLikeIn abi (CStruct abi fmt) CScalar := inferInstance
example : SlotMap fmt (CReflect.StructLike.fields (CStruct abi fmt)) := inferInstance
example (t : Tag fmt) :
    (SlotMap.field fmt (CReflect.bindingOf (CStruct abi fmt)) (0 : Fin 1) t).Fits
      (treeOf (CStruct abi fmt)).layout := SlotMap.field_fits _ _ _ _

abbrev sysv := Target.x86_64SysV
example : (layoutOf (CStruct sysv Format.byte)).size = 1 := by decide +kernel
example : (layoutOf (CStruct sysv (Format.words 0))).size = 0 := by decide +kernel
example : (layoutOf (CStruct sysv (Format.words 3))).size = 12 := by decide +kernel
example : offset sysv (Format.words 3) (0 : Fin 3) = 8 := by decide +kernel

example (n : Nat) : CReflect.CTypeLike (CStruct abi (Pair Format.byte (Format.words n))) CScalar :=
  inferInstance
example : (layoutOf (CStruct sysv (Pair Format.byte (Format.words 3)))).size = 16 := by decide +kernel
example : (layoutOf (CStruct sysv Nil)).size = 0 := by decide +kernel
example : CReflect.CTypeLike (CStruct abi (Pair Nil fmt)) CScalar := inferInstance
example : CReflect.CTypeLike (CStruct abi (Pair fmt Nil)) CScalar := inferInstance

/-! ## Ordinary pair overrides outrank derived dictionaries -/

private abbrev ByteUnit := Pair Format.byte Nil

private abbrev leafTrees {K ι : Type} (F : K) [Family.{0,0,0} F]
    [l : FieldLayouts sysv F] (id : ι) : FieldTrees sysv F ι :=
  ⟨fun t => @HasLayoutTreeIn.mk _ sysv (El F t) ι (l.atTag t) (.leaf id (l.atTag t).layout) rfl⟩

private def firstId? {ι : Type} : LayoutTree.Tree ι → Option ι
  | .record _ _ (n + 1) fields =>
    match (fields ⟨0, Nat.zero_lt_succ n⟩).ty with
    | .leaf id => some id
    | _ => none
  | _ => none

example : firstId? (treeOf (CStruct sysv ByteUnit)) = some CScalar.unsignedChar := rfl

section
private local instance : FieldTrees sysv ByteUnit String := leafTrees ByteUnit "field"
example : HasLayoutTree (CStruct sysv ByteUnit) String := inferInstance
example : HasLayoutTree (CStruct sysv (Pair Nil ByteUnit)) String := inferInstance
example : firstId? (treeOf (CStruct sysv (Pair ByteUnit Nil))) = some "field" := rfl
end

section
private local instance : FieldTrees sysv (Pair Nil Nil) String := FieldTrees.empty sysv (Pair Nil Nil) String
example : HasLayoutTree (CStruct sysv (Pair Nil Nil)) String := inferInstance
end

section
private local instance : FieldTrees sysv ByteUnit CScalar := leafTrees ByteUnit CScalar.signedChar
example : firstId? (treeOf (CStruct sysv ByteUnit)) = some CScalar.signedChar := rfl
example : firstId? (treeIn sysv (CStruct sysv (Pair Nil ByteUnit))) = some CScalar.signedChar := rfl
end

section
private local instance : FieldTrees sysv (Pair Format.byte Format.byte) CScalar :=
  leafTrees (Pair Format.byte Format.byte) CScalar.signedChar
example : firstId? (treeOf (CStruct sysv (Pair Format.byte Format.byte))) = some CScalar.signedChar := rfl
end

end Silmaril.ValueFamily.CStruct.Descriptors
