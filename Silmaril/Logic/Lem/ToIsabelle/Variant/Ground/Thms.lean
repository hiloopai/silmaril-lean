module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Linked
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Thms

/-! # Isabelle judgments on finite specializations of indexed groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground
open Core Datatype Datatype.Indexed
open Datatype.Indexed.Ground (Plan Checked model model_eq)
export Standard.Variant.Indexed.Ground (schema exports? published constructors)

variable {S : Datatype.Indexed.Schema} {P : Plan S.heads} (C : Checked P S.labels)

variable {D : TypeModel} (h : S.labels.Realizes D)

/-- The checked regular installation works over the original model
without any further representation premise. -/
theorem installed (q : Sentence C.fields.group.fragment) :
    (translate q).holds ⟨_, Regular.table (C.regular.realizes D) (Regular.nativeLeaves _)⟩ ↔
      q.holds ⟨_, model (F := C.fields) (C.regular.agrees D) h (C.regular.realizes D)⟩ := by
  rw [model_eq]; exact Regular.holds_iff _ _ q

variable {ss : Elaboration.Sources} (d : Standard.Linked .isabelle ss)
    (E : Variant.Exported d.development.world (schema C)) (same : Agrees S.header.old d.development.world.types D)

/-- The original indexed operations in the specialized carrier and
off-tag convention give the reduct of the final linked Isabelle model. -/
theorem reduct :
    (expand (Development.runtime d.development.world)).reduct (Regular.link d E.layout) =
      expand ⟨_, model same h E.layout⟩ := by
  rw [Regular.reduct d E.layout (Regular.nativeLeaves _), Regular.table_eq, model_eq]; rfl

theorem judgment_iff (q : Judgment C.fields.group.fragment) :
    (q.map (Regular.link d E.layout)).holds (expand (Development.runtime d.development.world)) ↔
      q.holds (expand ⟨_, model same h E.layout⟩) := by
  rw [← reduct C h d E same]; exact plain.sat_map _ _ _

theorem linked_iff (q : Sentence C.fields.group.fragment) :
    (translate (q.map (Regular.link d E.layout))).holds (expand (Development.runtime d.development.world)) ↔
      q.holds ⟨_, model same h E.layout⟩ := by
  rw [translate_map, judgment_iff C h d E same, satisfaction, restrict_expand]

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground
