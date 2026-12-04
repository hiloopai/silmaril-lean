module

public import Silmaril.Prelude.Unreachable.Defs

/-! # Facts about the unreachable interface

Only the chosen-marker law: `HasUnreachable.isUnreachable_unreachable`. There are no instances
to state facts about.
-/

@[expose] public section

namespace Silmaril

universe u

variable {α : Type u}

theorem HasUnreachable.isUnreachable_unreachable [RecognizesUnreachable α] [HasUnreachable α] :
    IsUnreachable (HasUnreachable.unreachable : α) :=
  HasUnreachable.unreachable_isUnreachable

end Silmaril
