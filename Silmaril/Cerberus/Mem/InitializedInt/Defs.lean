module

public import Silmaril.Cerberus.Mem.IntSlots.Defs

@[expose] public section
namespace Silmaril.Cerberus.Mem.Concrete.InitializedInt

/-- The pinned four-byte signed-`int` footprint at a concrete allocated pointer.
Alignment is explicit: the typed access operation itself does not check it. -/
structure Holds (s : State) (id addr value : Int) : Prop where
  aligned : addr % 4 = 0
  live : LiveInt s id addr
  bounded : IntRange value
  bytes : fetchBytes 4 addr s.bytes = encodeInteger 4 value
  plain : PlainAt s addr

/-- Local frame condition for intervening steps. Other allocations and bytes may
change. At this footprint the ending allocation must be live and writable, and
both the value bytes and their pointer-copy metadata must be unchanged. -/
structure Preserved (before after : State) (id addr : Int) : Prop where
  live : LiveInt after id addr
  bytes : fetchBytes 4 addr after.bytes = fetchBytes 4 addr before.bytes
  provenance : ∀ i : Nat, i < 4 →
    after.pointerBytes.lookup (addr + i) = before.pointerBytes.lookup (addr + i)

end Silmaril.Cerberus.Mem.Concrete.InitializedInt
