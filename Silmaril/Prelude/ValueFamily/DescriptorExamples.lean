module

import Silmaril.Prelude.ValueFamily.Metadata
import Silmaril.Prelude.ValueFamily.Thms
import Silmaril.Prelude.ValueFamily.Slots

/-! Singleton and value-varying family descriptors under ordinary imports. -/

namespace Silmaril.ValueFamily.DescriptorExamples

structure Reading where
  n : UInt64
abbrev Reading.FieldFamily : Descriptor Reading "field" := .mk
instance : FamilyClass (Descriptor Reading "field") := .const _ Unit (fun _ => UInt64)
instance : LabelsFamilyClass (Descriptor Reading "field") where
  labels _ := ⟨fun _ => some "seq"⟩
instance : OrderedFamilyClass (Descriptor Reading "field") where
  ordered _ := ⟨1, fun _ => 0, fun _ => (), fun _ => rfl, fun i => by omega⟩
instance : GetField Reading Reading.FieldFamily := ⟨fun _ r => r.n⟩
instance : SlotMap Reading.FieldFamily (.single "seq" UInt64) :=
  ⟨rfl, fun _ => rfl, fun _ _ h => (Option.some.inj h).symm⟩

def readAt {Fam T : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (f : Fam)
    [GetField T f] (j : Fin (Ordered.count f)) (x : T) : El f (fromFin f j) :=
  getField f (fromFin f j) x
example : readAt Reading.FieldFamily (0 : Fin 1) (Reading.mk 42) = (42 : UInt64) := rfl

-- Changing a descriptor's interpretation invalidates inherited order and labels.
example : True := by
  let _ : Family Reading.FieldFamily := ⟨Bool, fun _ => Nat⟩
  fail_if_success have _ : Ordered Reading.FieldFamily := inferInstance
  fail_if_success have _ : Labels Reading.FieldFamily := inferInstance
  trivial

example : Named Reading.FieldFamily ∧ UniqueLabels Reading.FieldFamily :=
  Labels.ofInjective Reading.FieldFamily (fun _ => "seq")
    (fun i j _ => @Subsingleton.elim (Fin 1) _ i j) (fun _ => rfl)

-- One descriptor type, many values with different vocabularies and payload types.
structure Schema where
  count : Nat
  types : Fin count → Type
  names : Fin count → Option String

instance : FamilyClass Schema := ⟨fun f => Fin f.count, Schema.types⟩
instance : LabelsFamilyClass Schema := ⟨fun f => ⟨f.names⟩⟩
instance : OrderedFamilyClass Schema := ⟨fun f => ⟨f.count, id, id, fun _ => rfl, fun _ => rfl⟩⟩

abbrev bytes : Schema := ⟨2, fun _ => UInt8, fun _ => none⟩
abbrev flags : Schema := ⟨1, fun _ => Bool, fun _ => some "valid"⟩

instance (f : Schema) : GetField (Tuple f) f := ⟨fun t x => x t⟩
example : readAt flags (0 : Fin 1) (T := Tuple flags) (fun _ => true) = true := rfl
example : readAt bytes (1 : Fin 2) (T := Tuple bytes) (fun _ => (7 : UInt8)) = (7 : UInt8) := rfl
example : Cardinality.count bytes = 2 := rfl
example : Positional.count flags = 1 := rfl
example : TagOrder bytes := inferInstance
example : FiniteTags flags := inferInstance

-- No separately installed equality dictionary, even on the abstract descriptor.
instance (f : Schema) : Union (Payload f) f := ⟨Sigma.mk⟩
instance (f : Schema) : GetTag (Payload f) f := ⟨Sigma.fst⟩
instance (f : Schema) : Variant (Payload f) f := ⟨Sigma.snd⟩
instance (f : Schema) : Coproduct (Payload f) f := ⟨fun _ _ => rfl, fun _ => rfl⟩
example (f : Schema) : KnownArm (Payload f) f := inferInstance
example : CheckTag (Payload flags) flags (0 : Fin 1) := inferInstance
example {Fam : Type _} [FamilyClass Fam] [OrderedFamilyClass Fam] (f : Fam) :
    DecidableEq (Tag f) := inferInstance

example {Fam : Type _} (f : Fam) [Family f] [Cardinality f] : True := by
  fail_if_success have _ : Ordered f := inferInstance
  trivial

-- Two positional arguments and arbitrarily many keyword arguments.
inductive Args
instance : Family Args := ⟨Fin 2 ⊕ String, fun _ => Nat⟩
instance : Labels Args := ⟨Sum.elim (fun _ => none) some⟩
instance : Positions Args := ⟨Sum.elim (fun i => some i.val) (fun _ => none)⟩
instance : Positional Args where
  count := 2
  index? := Sum.elim some (fun _ => none)
  fromFin := Sum.inl
  position_eq t := by cases t <;> rfl
  index_from _ := rfl
  from_index t i h := by cases t <;> cases h; rfl

example : ExactlyOne Args := by intro t; cases t <;> intro h <;> cases h
example : Positional.index? (F := Args) (Sum.inr "limit") = none := rfl

end Silmaril.ValueFamily.DescriptorExamples
