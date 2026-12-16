module

public import Silmaril.Prelude.ValueFamily.CStruct.Thms
public import Silmaril.Prelude.ValueFamily.CStruct.Pair
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Prelude.ValueFamily.Metadata
public import Silmaril.Prelude.ValueFamily.Algebra.Maps

/-! # Profile selection, optional labels and the cost of nested tail padding -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct.Examples

open ScalarABI

inductive One (X : Type) (name : Option String) : Type

variable {X : Type} {name : Option String}

instance : Family (One X name) := ⟨Fin 1, fun _ => X⟩
instance : Labels (One X name) := ⟨fun _ => name⟩
instance : Ordered (One X name) := ⟨1, id, id, fun _ => rfl, fun _ => rfl⟩

variable {A ι : Type} (abi : A)

instance [l : HasLayoutIn abi X] : FieldLayouts abi (One X name) := ⟨fun _ => l⟩
instance [HasLayoutIn abi X] [r : HasLayoutTreeIn abi X ι] : FieldTrees abi (One X name) ι :=
  ⟨fun _ => r⟩

abbrev sysv := Target.x86_64SysV
abbrev Number := One UInt32 (some "number")
abbrev Flags := One UInt8 none
abbrev Header := Pair Number Flags
abbrev Mode := One UInt8 (some "")
abbrev Flat := CStruct sysv (Pair Header Mode)
abbrev Nested := CStruct sysv (Pair (One (CStruct sysv Header) (some "header"))
  (One (CStruct sysv Mode) (some "mode")))

example : CReflect.CTypeLike Flat CScalar := inferInstance
example : CReflect.CTypeLikeIn sysv Nested CScalar := inferInstance
example : (layoutOf Flat).size = 8 := by decide +kernel
example : (layoutOf Nested).size = 12 := by decide +kernel
example : offset sysv (Pair Header Mode) (Sum.inr (0 : Fin 1)) = 5 := by decide +kernel
example : (placement sysv (Pair (One (CStruct sysv Header) (some "header"))
    (One (CStruct sysv Mode) (some "mode")))).offset ⟨1, by decide⟩ = 8 := by decide +kernel
example : layoutOf Flat ≠ layoutOf Nested := by decide +kernel
example : (layoutOf (CStruct sysv (Pair Header Mode) true)).toPair = (6, 1) := by decide +kernel

example : label? Flags (0 : Fin 1) = none := rfl
example : label? Mode (0 : Fin 1) = some "" := rfl
example : (orderedSlots Flags).name (0 : Fin 1) ≠ (orderedSlots Mode).name (0 : Fin 1) := by
  decide +kernel
example : Struct Flat (Pair Header Mode) := inferInstance

def header : CStruct sysv Header :=
  (pairIso sysv Number Flags).toFun (⟨fun _ => (17 : UInt32)⟩, ⟨fun _ => (1 : UInt8)⟩)

example : LayoutIso (CStruct sysv Header × CStruct sysv Mode) Flat := inferInstance
example : project Header (Sum.inr (0 : Fin 1)) header = (1 : UInt8) := rfl
example : ProjectField (CStruct sysv Header) Header (Sum.inr (0 : Fin 1)) := inferInstance

abbrev Length := One (CLayout.Ranked .long Int64) (some "length")

example : (layoutOf (CStruct sysv Length)).size = 8 := by decide +kernel
example : (layoutOf (CStruct Target.win64 Length)).size = 4 := by decide +kernel
example : LayoutIso (CStruct sysv Length) (CStruct Target.win64 Length) := inferInstance
example : True := by
  fail_if_success have : HasLayoutIn sysv (CStruct Target.win64 Length) := inferInstance
  fail_if_success have : HasLayout (CStruct sysv (One (CStruct Target.win64 Length) none)) := inferInstance
  trivial

/-- Exposing the count alone loses the flag. Neither geometry nor this
intersection licenses a total inverse. -/
structure Reading where
  count : UInt32
  valid : Bool

instance : Intersection Reading Number := ⟨fun _ x => x.count⟩

example (x : Reading) : (of sysv Number x).get (0 : Fin 1) = x.count := rfl
example : ¬ Nonempty (Product Reading Number) := by
  rintro ⟨p⟩
  have h := (p.assemble_project ⟨7, false⟩).symm.trans (p.assemble_project ⟨7, true⟩)
  exact Bool.noConfusion (congrArg Reading.valid h)

example : True := by
  fail_if_success have : LayoutIso Reading (CStruct sysv Number) := inferInstance
  trivial

section Units

variable {Fam : Type} [FamilyClass.{0,0,0} Fam] (f : Fam) [Ordered f] [Labels f]
  (abi : ScalarABI.Target) [FieldLayouts abi f] [FieldTrees abi f Nat]

example : HasLayoutTree (CStruct abi (Pair Nil f)) Nat := inferInstance
example : HasLayoutTree (CStruct abi (Pair f Nil)) Nat := inferInstance
example : CReflect.CTypeLikeIn abi (CStruct abi (Pair (Pair Nil Nil) f)) Nat := inferInstance
example : CReflect.CTypeLike (CStruct abi (Pair f (Pair Nil Nil))) Nat := inferInstance

example (t : Tag f) :
    (fieldProvider abi (Pair Nil (Pair f Nil)) (Sum.inr (Sum.inl t))).tree =
      (fieldProvider abi f t).tree := rfl

example : (treeOf (CStruct abi (Pair Nil f))).layout = layoutOf (CStruct abi (Pair Nil f)) :=
  HasLayoutTree.layout_eq
example : CReflect.CTypeLike (CStruct abi (Pair Nil Nil)) ScalarABI.CScalar := inferInstance
example : (treeOf (CStruct abi (Pair Nil Nil))).layout = layoutOf (CStruct abi (Pair Nil Nil)) :=
  HasLayoutTree.layout_eq

example : HasLayoutTree (CStruct abi (Pair Nil Nil)) Nat := by
  letI := FieldTrees.empty abi (Pair Nil Nil) Nat
  infer_instance

/-- A scalar fallback on the nonempty side must not replace its local provider. -/
example {ι : Type} [FieldTrees abi Number ι] (t : Tag Number) :
    (fieldProvider abi (Pair (Pair Nil Nil) (Pair Number Nil)) (Sum.inr (Sum.inl t))).tree =
      (fieldProvider abi Number t).tree := rfl

example : ¬ EmptyTags Number := fun h => h.absurd (0 : Fin 1)

example : True := by
  have : FieldTrees abi Number ScalarABI.CScalar := inferInstance
  have : FieldTrees abi f Nat := inferInstance
  fail_if_success have : HasLayoutTree (CStruct abi (Pair f Number)) Nat := inferInstance
  trivial

end Units

section Abstract

variable {Fam : Type _} (F : Fam) [Family.{_,0,0} F]

example (T : Type) [Intersection T F] (x : T) (t : Tag F) :
    (of abi F x).get t = project F t x := rfl
example (T : Type) [Intersection T F] [Product T F] : LayoutIso T (CStruct abi F) := inferInstance
example [Ordered F] [l : ∀ t, HasLayoutIn abi (El F t)] : HasLayout (CStruct abi F) := inferInstance
example [Ordered F] [Labels F] [l : ∀ t, HasLayoutIn abi (El F t)]
    [∀ t, @HasLayoutTreeIn _ abi (El F t) ι (l t)] :
    CReflect.CTypeLikeIn abi (CStruct abi F) ι := inferInstance
example {Other : Type _} (G : Other) [Family.{_,0,0} G] (m : Pull F G) (x : CStruct abi G) : CStruct abi F :=
  m.lift x

end Abstract
end Silmaril.ValueFamily.CStruct.Examples
