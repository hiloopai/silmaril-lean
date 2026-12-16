module

public import Silmaril.Prelude.ValueFamily.Defs
public import Silmaril.Prelude.CReflect.Defs

/-! # Declaration-order agreement with typed reflection -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam : Type _} (F : Fam) [Family.{_,0,0} F] [Labels F] [Ordered F]

/-- A present label must agree. An absent label makes no claim about the display name. -/
class SlotMap (s : CReflect.Slots) : Prop where
  count_eq : Ordered.count F = s.count
  type_eq : ∀ t, El F t = s.type (s.fromFin ((toFin F t).cast count_eq))
  label_eq : ∀ t n, label? F t = some n → n = s.name (s.fromFin ((toFin F t).cast count_eq))

variable (s : CReflect.Slots) [m : SlotMap F s]

abbrev SlotMap.index (t : Tag F) : s.Index := s.fromFin ((toFin F t).cast m.count_eq)
abbrev SlotMap.tag (i : s.Index) : Tag F := fromFin F ((s.toFin i).cast m.count_eq.symm)

@[simp] theorem SlotMap.tag_index (t : Tag F) : tag F s (index F s t) = t := by
  simp [tag, index, s.to_from, fromFin, toFin, Ordered.from_to]

@[simp] theorem SlotMap.index_tag (i : s.Index) : index F s (tag F s i) = i := by
  simp [index, tag, fromFin, toFin, Ordered.to_from, s.from_to]

theorem SlotMap.tag_type (i : s.Index) : El F (tag F s i) = s.type i :=
  (m.type_eq _).trans (congrArg s.type (index_tag F s i))

/-- Transport the given dictionaries, without a new instance search. -/
def SlotMap.atSlot {H : Type → Sort _} (data : ∀ t, H (El F t)) (i : s.Index) : H (s.type i) :=
  tag_type F s i ▸ data (tag F s i)

def SlotMap.atTag {H : Type → Sort _} (data : ∀ i, H (s.type i)) (t : Tag F) : H (El F t) :=
  (m.type_eq t).symm ▸ data (index F s t)

end Silmaril.ValueFamily
