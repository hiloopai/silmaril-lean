module

public import Silmaril.Prelude.ByteStruct.Reflection.Defs
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.ValueFamily.Metadata
public import Silmaril.Prelude.ValueFamily.Thms

/-! # Value families for reflected records

A nominal enumeration indexes the same table of typed projections as the C
record. None of the value dictionaries needs a layout, ABI or byte image. -/

@[expose] public section
namespace Silmaril.ByteStruct.ReflectedField
open ValueFamily

variable {T τ : Type} {n : Nat}

/-- Check the inverse on finite positions with a single list equation. -/
theorem index_get (tags : List τ) (index : τ → Fin tags.length)
    (h : tags.map (fun t => (index t).val) = List.range tags.length)
    (i : Fin tags.length) : index (tags.get i) = i := by
  apply Fin.ext
  simpa using congrArg (fun xs : List Nat => xs[i.val]?) h

/-- Tags compare by ordinal, without a quadratic constructor-pair match. -/
def tagDecEq (index : τ → Fin n) (atIndex : Fin n → τ)
    (left : ∀ t, atIndex (index t) = t) : DecidableEq τ :=
  fun a b => decidable_of_iff (index a = index b)
    ⟨fun h => (left a).symm.trans ((congrArg atIndex h).trans (left b)), congrArg index⟩

/-- Expose the same map at the record's singleton arm for binding queries. -/
instance (priority := low) {K : Type _} (F : K) (T : Type) [Family.{_,0,0} F]
    [Labels F] [Ordered F] [CReflect.StructLike T]
    [h : SlotMap F (CReflect.StructLike.fields T)] (v : (CReflect.shapeOf T).variants.Index) :
    SlotMap F ((CReflect.shapeOf T).fields v) := h

variable (ms : Fin n → ReflectedField T) (index : τ → Fin n)

abbrev fieldFamily : FamilyClass (Descriptor T "field") :=
  .const _ τ fun t => (ms (index t)).type

abbrev fieldLabels : @LabelsFamilyClass _ (fieldFamily ms index) := by
  letI := fieldFamily ms index
  exact ⟨fun _ => ⟨fun t => some (ms (index t)).name⟩⟩

variable (atIndex : Fin n → τ)
  (left : ∀ t, atIndex (index t) = t) (right : ∀ i, index (atIndex i) = i)

abbrev fieldOrder : @OrderedFamilyClass _ (fieldFamily ms index) := by
  letI := fieldFamily ms index
  exact ⟨fun _ => ⟨n, index, atIndex, left, right⟩⟩

variable (F : Descriptor T "field")

abbrev family := @FamilyClass.family _ (fieldFamily ms index) F

theorem named :
    @Named _ F (family ms index F) ((fieldLabels ms index).labels F) := fun _ => rfl

abbrev intersection : @Intersection _ T F (family ms index F) :=
  @Intersection.mk _ _ _ (family ms index F) (fun t => (ms (index t)).get)

theorem slotMap :
    @SlotMap _ F (family ms index F) ((fieldLabels ms index).labels F)
      ((fieldOrder ms index atIndex left right).ordered F) (structLike ms).fields :=
  @SlotMap.mk _ F (family ms index F) ((fieldLabels ms index).labels F)
    ((fieldOrder ms index atIndex left right).ordered F)
    _ rfl (fun _ => rfl) (fun _ _ h => (Option.some.inj h).symm)

end Silmaril.ByteStruct.ReflectedField
