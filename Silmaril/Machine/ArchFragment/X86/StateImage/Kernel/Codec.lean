module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Defs
public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec

/-! # Projections of kernel storage. No pointer dereference. -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Kernel

variable {shadow : Shadow} {extent : Nat}

def embedded? (x : Image (thread shadow extent)) : Option (Image (fpstate extent)) := do
  let f ← x.nested? "fpu" (fpu extent)
  f.nested? "__fpstate" (fpstate extent)

/-- Require the stored kernel size to match the requested layout and fit
inside the captured extent. Neither user_size nor the pointer chooses a format. -/
def payload? (x : Image (fpstate extent)) (l : Layout) : Option (Image l) := do
  let n ← x.read? "size" 4
  guard (n.toNat == l.size && l.size ≤ extent)
  return ⟨← x.window? 64 l.size⟩

def tls? (x : Image (thread shadow extent)) (i : Fin 3) : Option (Image descriptor) := do
  return ⟨← x.window? (8 * i.val) descriptor.size⟩

def word (x : Image descriptor) : BitVec 64 := x.bits

/-- Raw BASE and LIMIT before interpreting granularity, type or presence. -/
def base (x : Image descriptor) : BitVec 32 :=
  (word x).extractLsb' 56 8 ++ (word x).extractLsb' 16 24

def limit (x : Image descriptor) : BitVec 20 :=
  (word x).extractLsb' 48 4 ++ (word x).extractLsb' 0 16

def access (x : Image descriptor) : BitVec 8 := (word x).extractLsb' 40 8
def flags (x : Image descriptor) : BitVec 4 := (word x).extractLsb' 52 4

def pack (b : BitVec 32) (l : BitVec 20) (a : BitVec 8) (f : BitVec 4) : Image descriptor :=
  ⟨b.extractLsb' 24 8 ++ f ++ l.extractLsb' 16 4 ++ a ++
    b.extractLsb' 0 24 ++ l.extractLsb' 0 16⟩

def bitmap? (x : Image ioBitmap) : Option (Image Linux.ioPerm) := do
  guard ((← x.read? "max" 4).toNat ≤ Linux.ioPerm.size)
  x.nested? "bitmap" Linux.ioPerm

end Silmaril.Machine.ArchFragment.X86.StateImage.Kernel
