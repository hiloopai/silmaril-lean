module

public import Silmaril.Prelude.CEnum.Finite.Defs
public import Silmaril.Prelude.ValueFamily.Thms
public import Silmaril.Prelude.ValueFamily.Metadata

/-! # A finite value is a coproduct of nullary alternatives -/

@[expose] public section
namespace Silmaril.CEnum

variable (T : Type) [CEnum T] [o : Ordinal T] [IntegerCode (Code T)]

/-- Erased payload sources do not acquire a unit-valued variant family. -/
instance [Finite T] : ValueFamily.FamilyClass (ValueFamily.Descriptor T "enum") :=
  .const _ (Tag T) (fun _ => Unit)

variable [Finite T]

instance : ValueFamily.LabelsFamilyClass (ValueFamily.Descriptor T "enum") where
  labels _ := ⟨fun t => some (o.name t)⟩

instance : ValueFamily.OrderedFamilyClass (ValueFamily.Descriptor T "enum") where
  ordered _ := ⟨o.count, o.index, o.tagAt, o.tagAt_index, o.index_tagAt⟩

variable (F : ValueFamily.Descriptor T "enum")

instance : ValueFamily.Union T F := ⟨fun t _ => Finite.restore t⟩
instance : ValueFamily.GetTag T F := ⟨project⟩
instance : ValueFamily.Variant T F := ⟨fun _ => ()⟩

instance : ValueFamily.Coproduct T F where
  unpack_inject t _ := congrArg (fun s : Tag T => (⟨s, ()⟩ : ValueFamily.Payload F))
    (Finite.project_restore t)
  inject_unpack := Finite.restore_project

/-- Resolve the keyed equality while the tag type is still abstract. Lean's
module compiler cannot eta-expand equality of a private enum's associated
tag at a consumer site. Both operations use the standard family defaults. -/
instance (priority := low + 1) (t : ValueFamily.Tag F) : ValueFamily.CheckTag T F t :=
  ValueFamily.CheckTag.ofGetTag t

instance (priority := low + 1) : ValueFamily.KnownArm T F := inferInstance

theorem variants_named : ValueFamily.Named (Variants T) := fun _ => rfl

/-- An arbitrary ordinal table may repeat display names. Require a check on
the declaration-order names before using them as unique addresses. -/
theorem variants_uniqueLabels (h : ∀ i j, nameAt T i = nameAt T j → i = j) :
    ValueFamily.UniqueLabels (Variants T) :=
  (ValueFamily.Labels.ofInjective (Variants T) (nameAt T) h
    fun t => congrArg (fun x => some (o.name x)) (o.tagAt_index t).symm).2

/-- A certificate on the list of names suffices for the whole family. -/
theorem variantLabels_of_nodup (h : (List.ofFn (nameAt T)).Nodup) :
    ValueFamily.Named (Variants T) ∧ ValueFamily.UniqueLabels (Variants T) := by
  refine ⟨variants_named T, variants_uniqueLabels T fun i j eq => Fin.ext ?_⟩
  exact (h.getElem_inj (hi := by simp) (hj := by simp)).mp (by simpa using eq)

theorem variant_toFin (x : T) :
    ValueFamily.toFin (Variants T) (ValueFamily.getTag (Variants T) x) = variant x := rfl

end Silmaril.CEnum
