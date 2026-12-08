module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! Optional connection to the actual executor performer. No host effect is
replaced by lookup: this predicate covers only its no-write exhaustion branch. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime
open Core.Closure Core.Closure.Executor

def ExhaustedRequest {H : Type} (ops : Preparation H) (heap : H) (address : Nat) : Prop :=
  ∃ cursor, Iterator.rangeCursor? (ops.project heap) .iterator ⟨address⟩ = some cursor ∧
    cursor.advance = none

end Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime
