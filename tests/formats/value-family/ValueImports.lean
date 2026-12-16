module

import ValueFixture
import Silmaril.Prelude.ValueFamily.Metadata
import Silmaril.Prelude.ValueFamily.Algebra.Thms
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Prelude.ValueFamily.Index
import Silmaril.Prelude.ValueFamily.CStruct.Thms
import Silmaril.Prelude.ValueFamily.CStruct.Pair
import Silmaril.Prelude.ValueFamily.CUnion.Thms
import Silmaril.Prelude.ValueFamily.CUnion.Reflect
import Silmaril.Prelude.CEnum.Finite.Thms

open Silmaril ValueFamily ValueFixture
open ScalarABI (Target CScalar)
namespace ValueImports

abbrev small := Reading.FieldFamily UInt8
abbrev wide := Reading.FieldFamily UInt64
abbrev both := Pair small wide

theorem named {T : Type} (x : Reading T) :
    let F := Reading.FieldFamily T
    let t := Reading.FieldTag.value
    project F t x = x.value ∧
    SlotMap.index F (CReflect.StructLike.fields (Reading T)) t = Reading.field.value ∧
    Product.assemble (F := F) (fields F x) = x :=
  ⟨rfl, rfl, Product.assemble_project x⟩

def count {Fam : Type} [FamilyClass Fam] [OrderedFamilyClass Fam] (F : Fam) := Ordered.count F

theorem generated (x : Reading UInt64) :
    x[fieldKey wide Reading.FieldTag.value] = x.value ∧
    count wide = 1 ∧ count Mark.VariantFamily = 2 ∧ count State.VariantFamily = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem checked (x : Positive) :
    Ordered.count Positive.FieldFamily = 1 ∧ project Positive.FieldFamily Positive.Key.value x = x.value := by
  fail_if_success have := (inferInstance : Product Positive Positive.FieldFamily)
  exact ⟨rfl, rfl⟩

theorem renamed :
    CName.Agrees Positive Positive.FieldFamily ∧
    cNameOf Positive.FieldFamily = .struct (.named "positive_count") none :=
  ⟨inferInstance, rfl⟩

theorem toSecondABI (x : Reading UInt64) :
    let iso := (inferInstance : LayoutIso (Reading UInt64) (CStruct Target.i386SysV wide))
    iso.invFun (iso.toFun x) = x ∧ (iso.toFun x).get Reading.FieldTag.value = x.value :=
  ⟨LayoutIso.left_inv x, rfl⟩

def left : Pull small both := Map.of Sum.inl (fun _ => id)
def right : Push wide both := Map.of Sum.inr (fun _ => id)

theorem combine (a : Reading UInt8) (b : Reading UInt64) :
    let p := (fields small a, fields wide b)
    let x : CStruct Target.x86_64SysV both := ⟨Pair.join p⟩
    Pair.split x.get = p ∧ (left.lift x : Reading UInt8) = a ∧
    push right ⟨Reading.FieldTag.value, b.value⟩ = ⟨.inr Reading.FieldTag.value, b.value⟩ :=
  ⟨Pair.split_join _, Product.assemble_project a, rfl⟩

abbrev sysv := Target.x86_64SysV

local instance (abi : Target) (T : Type) [l : HasLayoutIn abi T] :
    FieldLayouts abi (Reading.FieldFamily T) :=
  ⟨fun t => by cases t; exact l⟩

theorem padding :
    (layoutOf (CStruct sysv both)).toPair = (16, 8) ∧
    (layoutOf (CStruct sysv both true)).toPair = (9, 1) ∧
    (layoutOf (CStruct Target.i386SysV both)).toPair = (12, 4) := by decide +kernel

abbrev marks := Mark.VariantFamily
abbrev Bare := ValueFamily.CUnion sysv marks
abbrev Tagged := TaggedUnion sysv marks UInt16

def arms : ArmBundle sysv marks CScalar := ArmBundle.of sysv marks Mark trivial
local instance : ArmLayouts sysv marks := arms.layouts
local instance : ArmTrees sysv marks CScalar := arms.trees

theorem cNames :
    CName.Agrees Mark marks ∧ cNameOf marks = .struct .anonymous (some "mark_t") := by
  fail_if_success have := cNameOf Bare
  fail_if_success have := cNameOf both
  exact ⟨inferInstance, rfl⟩

theorem carriers (m : Mark) :
    let b := (inferInstance : LayoutIso Mark Bare)
    let t := (inferInstance : LayoutIso Bare Tagged)
    b.invFun (t.invFun (t.toFun (b.toFun m))) = m ∧
    (t.toFun (b.toFun m)).code = CEnum.flatten m := by
  refine ⟨?_, ?_⟩
  · rw [LayoutIso.left_inv, LayoutIso.left_inv]
  · cases m <;> rfl

theorem overlap :
    Nonempty (CReflect.CTypeLike Bare CScalar) ∧ Nonempty (CReflect.CTypeLike Tagged CScalar) ∧
    (layoutOf Bare).toPair = (4, 4) ∧ (layoutOf Tagged).toPair = (8, 4) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, by decide +kernel⟩

theorem known (n : UInt32) :
    KnownArm.recover? (F := marks) Mark.VariantTag.finish (Mark.finish n) = some n ∧
    CheckTag.check (F := marks) (t := Mark.VariantTag.begin) (Mark.finish n) = false :=
  ⟨rfl, rfl⟩

def bytes : Mark → ByteArray
  | .begin n | .finish n => Blob.bytes n

theorem noDiscriminator (read : ByteArray → Mark.VariantTag) :
    ¬ (∀ m, read (bytes m) = getTag marks m) := by
  intro h
  have bad := (h (.begin 0)).symm.trans (h (.finish 0))
  have impossible : (0 : Fin 2) = 1 := congrArg Mark.variantIndex bad
  contradiction

theorem signed :
    (CEnum.variant State.ready).val = 0 ∧ CEnum.intCodeAt State 0 = 17 ∧
    CEnum.sortedCodes State = [-4, 17] ∧ CEnum.decodeInt? State 252 = none := by
  fail_if_success have := (inferInstance : CEnum.Finite Mark)
  exact ⟨rfl, rfl, CEnum.sortedCodes_eq_of_perm _ (by decide) (by decide +kernel), rfl⟩

end ValueImports
