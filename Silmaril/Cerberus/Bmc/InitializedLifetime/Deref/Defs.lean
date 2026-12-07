module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Deref

open InitializedPointers Preexec

/-- One evaluated Kill operand in the `PtrValidForDeref` lifetime term.
`beforeKill` denotes forward `hb(memop, kill)`. -/
structure KillRow where
  id : ActionId
  guard : Bool
  beforeKill : Bool
  pointer : ObjectFields

/-- Singleton allocated-PNVI projection of `not (or invalid)` in the pinned
`ptr_valid_for_deref_asserts`. This is the lifetime component only; null,
alignment, provenance bounds, and the typed dereference branch are separate. -/
def result (id : ActionId) (guard : Bool) (ptr : ObjectFields) (kills : List KillRow) : Bool :=
  !(kills.any fun k => !pair id ⟨k.id, guard, k.guard, k.beforeKill⟩ ptr k.pointer)

/-- The installed Memop assertion is an equality that can be satisfied with a
false *result*. It is not the assertion that the pointer survives all kills. -/
def binding (id : ActionId) (guard : Bool) (ptr : ObjectFields) (kills : List KillRow)
    (bound : Bool) : Bool :=
  bound == result id guard ptr kills

end Silmaril.Cerberus.Bmc.InitializedLifetime.Deref
