module

public import Silmaril.Languages.Starlark.Lists.StringIndex.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.StringIndex

public section

namespace Silmaril.Languages.Starlark.Lists.StringIndex

theorem bounds_iff (length : Nat) (index : Value) (out : Except Error (Fin length)) :
    Bounds length index out ↔ normalizeStringIndex length index = out :=
  Proofs.Languages.Starlark.Lists.StringIndex.bounds_iff length index out

theorem reads_iff (state : State) (bytes : Array UInt8) (index : Value) (out : Outcome Value) :
    Reads bytes index state out ↔ (fromExcept (readStringIndex bytes index) : Meaning Value) state = out :=
  Proofs.Languages.Starlark.Lists.StringIndex.reads_iff state bytes index out

/-- Ordinary string receivers (canonical UTF-8 or raw bytes) use the same
judgment. Cursor views still dispatch through their separate index rules. -/
theorem readIndex_iff {receiver : Value} {bytes : Array UInt8} (source : receiver.stringBytes? = some bytes)
    (state : State) (index : Value) (out : Outcome Value) :
    Reads bytes index state out ↔ readIndex receiver index state = out := by
  cases receiver <;> simp [Value.stringBytes?] at source
  all_goals subst bytes; exact reads_iff ..

/-- A successful read preserves all state and has exactly the selected byte. -/
theorem reads_bytes {state bytes index value reached} (ran : Reads bytes index state (.ok value reached)) :
    reached = state ∧ ∃ offset : Fin bytes.size, Bounds bytes.size index (.ok offset) ∧
      value.stringBytes? = some #[bytes[offset.val]'(offset.isLt)] :=
  Proofs.Languages.Starlark.Lists.StringIndex.reads_bytes ran

end Silmaril.Languages.Starlark.Lists.StringIndex
