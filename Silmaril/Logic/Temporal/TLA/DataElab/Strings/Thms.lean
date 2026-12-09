module

public import Silmaril.Logic.Temporal.TLA.DataElab.Strings.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Strings.Thms

/-! # Admitted literals denote members of `STRING = Seq(Char)` -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Strings

open Data.Tagged
open DataElab.Tagged (Policy CollectionPolicy)

universe u

variable (policy : Policy.{u}) (collection : CollectionPolicy.{u}) (repertoire : Repertoire)
  (valuation : Valuation Value.{u}) (w : Nat → Value.{u})

/-- A literal denotes its decoded string, `"c₁…cₙ" = <<c₁, …, cₙ>>`. -/
theorem eval_string (value : String) :
    eval policy collection repertoire valuation (.string rfl value) w = Value.string value := rfl

/-- `STRING` denotes `Seq(Char)` over the repertoire. -/
theorem eval_STRING (invalid : SequencePolicy.{u}) :
    eval policy collection repertoire valuation stringSet w =
      Value.seq invalid (.set (SetData.characters repertoire)) := by
  rw [Value.seq_characters]
  rfl

theorem Literal.eval_eq (literal : Literal repertoire) :
    eval policy collection repertoire valuation literal.expr.term w = Value.string literal.value := by
  rw [literal.lowered]
  rfl

/-- The membership bridge: an admitted literal is in `STRING = Seq(Char)`. -/
theorem Literal.eval_mem (literal : Literal repertoire) :
    (SetData.strings repertoire).mem (eval policy collection repertoire valuation literal.expr.term w) := by
  rw [literal.eval_eq, SetData.string_mem_strings_iff_firstOutside]
  exact literal.admitted

end Silmaril.Logic.Temporal.TLA.DataElab.Strings
