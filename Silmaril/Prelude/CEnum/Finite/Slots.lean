module

public import Silmaril.Prelude.CEnum.Finite.Family
public import Silmaril.Prelude.ValueFamily.Slots

/-! # Agreement between semantic enum tags and reflected alternatives -/

@[expose] public section
namespace Silmaril.CEnum

open CReflect

variable (T : Type) [CEnum T] [o : Ordinal T]

/-- Each stored alternative is identified by a tag and carries no payload. -/
abbrev alternatives : Slots :=
  ⟨o.count, Tag T, o.index, o.tagAt, o.tagAt_index, o.index_tagAt, o.name, fun _ => Unit⟩

variable [IntegerCode (Code T)] [Finite T]

instance (F : ValueFamily.Descriptor T "enum") : ValueFamily.SlotMap F (no_index (alternatives T)) where
  count_eq := rfl
  type_eq _ := rfl
  label_eq t _ h := (Option.some.inj h).symm.trans (congrArg o.name (o.tagAt_index t).symm)

end Silmaril.CEnum
