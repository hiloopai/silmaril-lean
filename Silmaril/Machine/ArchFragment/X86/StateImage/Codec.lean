module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Defs
public import Silmaril.Prelude.Bytes.Digits.Defs

/-! # Exact-length little-endian state images -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage

def decode? (l : Layout) (bytes : List UInt8) : Option (Image l) :=
  if bytes.length = l.size then some ⟨.ofNat _ (KBytes.leVal bytes)⟩ else none

namespace Image
variable {l : Layout}

def encode (x : Image l) : List UInt8 := KBytes.unpack l.size x.bits.toNat

def window? (x : Image l) (off width : Nat) : Option (BitVec (8 * width)) :=
  if off + width ≤ l.size then some (x.bits.extractLsb' (8 * off) (8 * width)) else none

def read? (x : Image l) (name : String) (width : Nat) : Option (BitVec (8 * width)) := do
  let (off, field) ← l.find? name
  guard (field.size == width)
  x.window? off width

/-- Explicit reinterpretation of an entire named subrecord. -/
def nested? (x : Image l) (name : String) (inner : Layout) : Option (Image inner) :=
  (x.read? name inner.size).map Image.mk

end Image
end Silmaril.Machine.ArchFragment.X86.StateImage
