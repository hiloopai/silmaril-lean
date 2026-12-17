module

public import Silmaril.Prelude.Bits.Defs

/-! # Checked bit offsets and boundaries

`ofKBytes?` validates cached byte lengths before the zero-copy leaf conversion.
`get?`, `read?`, and `slice?` check ranges only: their source must already satisfy
`wf = true` for the standard list contracts. A bit offset is in `[0, len)`;
a window boundary may be at EOF when its width is zero. Packed values retain
`KBits`' octet layout, so a one-bit true read is `0x80`, not `1`.
-/

@[expose] public section
namespace Silmaril.KBits

/-- Check cached byte lengths, then relabel lengths without copying packed leaves. -/
def ofKBytes? (bytes : KBytes) : Option KBits :=
  if bytes.wf then some (ofKBytes bytes) else none

/-- The canonical packed window, if its half-open range is within the cached length. -/
def read? (t : KBits) (off width : Nat) : Option Nat :=
  if off + width ≤ t.len then some (t.read off width) else none

/-- The bit window, if its half-open range is within the cached length. -/
def slice? (t : KBits) (off width : Nat) : Option KBits :=
  if off + width ≤ t.len then some (t.slice off width) else none

/-- A bit at a logical MSB-first offset. The EOF boundary has no bit. -/
def get? (t : KBits) (off : Nat) : Option Bool :=
  if off < t.len then some (Packed.pbit (t.read off 1) 0) else none

end Silmaril.KBits
