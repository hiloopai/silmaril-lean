module
public import Silmaril.Formats.Lemon.Table.Runtime.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime

/-- A collision at a nonnegative offset cannot return even a valid action
stored there for another symbol. -/
public theorem Packed.slot_tag_miss (table : Packed) (offset : Int) (symbol : Nat)
    (miss : table.tags[(offset + (symbol : Int)).toNat]? ≠ some symbol) :
    table.slot offset symbol = none := by
  simp [Packed.slot, show (table.tags[(offset + (symbol : Int)).toNat]? == some symbol) = false by
    simpa using miss]

/-- A matching tag preserves the action verbatim, including an error code. -/
public theorem Packed.slot_tag_hit (table : Packed) (offset : Int) (symbol : Nat)
    (nonnegative : 0 ≤ offset + (symbol : Int))
    (hit : table.tags[(offset + (symbol : Int)).toNat]? = some symbol) :
    table.slot offset symbol = table.actions[(offset + (symbol : Int)).toNat]? := by
  simp [Packed.slot, hit, Int.not_lt.mpr nonnegative]

public theorem Tables.terminal_pending (table : Tables) (rule : RuleId) (input : Lookahead) :
    table.terminal (.pending rule) input = some (.reduce rule) := rfl

end Silmaril.Formats.Lemon.Table.Runtime
