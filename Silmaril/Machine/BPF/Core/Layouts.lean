module

public import Silmaril.Machine.BPF.Core.Defs

/-! # Two BTF layouts for the same named field and their section metadata -/

@[expose] public section
namespace Silmaril.Machine.BPF.Core.Layouts
open BTF

/-- Empty, S, x, 0:0, p, 0, S___v, y, E, A, A___v, B, u. -/
def names : Bytes :=
  [0, 83, 0, 120, 0, 48, 58, 48, 0, 112, 0, 48, 0, 83, 95, 95, 95, 118, 0,
   121, 0, 69, 0, 65, 0, 65, 95, 95, 95, 118, 0, 66, 0, 117, 0]

def uint (sz : Nat) : Node := ⟨33, .int sz 0 0 (8 * sz)⟩

def source : Graph :=
  ⟨[uint 4, ⟨1, .struct_ 4 false [⟨3, 1, 0, 0⟩]⟩], names⟩

/-- S___v puts y first and moves x to a new byte offset and member index. -/
def destination (off size : Nat) : Graph :=
  ⟨[uint size, uint 4, ⟨13, .struct_ (off + size) false
      [⟨19, 2, 0, 0⟩, ⟨3, 1, off * 8, 0⟩]⟩], names⟩

def offsetRelo : CoreRelo := ⟨0, 2, 5, .fieldByteOffset⟩

def metadata : Ext := ⟨[], [], [⟨9, [offsetRelo]⟩]⟩

def load (dst base : ISA.Reg) : Slot := ⟨0x61, dst, base, 0, 0⟩

end Silmaril.Machine.BPF.Core.Layouts
