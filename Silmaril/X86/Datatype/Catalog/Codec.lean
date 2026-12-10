module

public import Silmaril.X86.Datatype.Packed.Defs
public import Silmaril.Numeric.Integer
public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.X87Extended80.Storage

/-! # Typed, lossless scalar and packed encodings -/

@[expose] public section

namespace Silmaril.X86.Datatype

open Numeric Numeric.Ieee754

inductive WordSize where
  | byte | word | dword | qword
  deriving DecidableEq, Repr

def WordSize.bits : WordSize → Nat
  | .byte => 8
  | .word => 16
  | .dword => 32
  | .qword => 64

def WordSize.format (w : WordSize) (s : Signedness) : IntFormat :=
  ⟨w.bits, s, by cases w <;> decide⟩

inductive Bcd where
  | unpacked | pair | x87
  deriving DecidableEq, Repr

def Bcd.bits : Bcd → Nat
  | .unpacked | .pair => 8
  | .x87 => 80

/-- A fixed sign is binding. An unqualified integer lane takes the caller's signedness. -/
inductive Scalar where
  | integer (size : WordSize) (fixed : Option Signedness)
  | half | single | double | extended
  | decimal (kind : Bcd)
  deriving DecidableEq, Repr

namespace Scalar

def width : Scalar → Nat
  | .integer w _ => w.bits
  | .half => 16
  | .single => 32
  | .double => 64
  | .extended => 80
  | .decimal b => b.bits

/-- Raw carriers. BCD has unused fields and non-digit nibbles, so its carrier keeps the bits. -/
def Storage (s : Signedness) : Scalar → Type
  | .integer w fixed => Integer (w.format (fixed.getD s))
  | .half => Binary16
  | .single => Binary32
  | .double => Binary64
  | .extended => X87Extended80
  | .decimal b => BitVec b.bits

def ofBits (s : Signedness) : (a : Scalar) → BitVec a.width → a.Storage s
  | .integer _ _, x => ⟨x⟩
  | .half, x => ⟨x⟩
  | .single, x => ⟨x⟩
  | .double, x => ⟨x⟩
  | .extended, x => X87Extended80.ofBits x
  | .decimal _, x => x

def toBits (s : Signedness) : (a : Scalar) → a.Storage s → BitVec a.width
  | .integer _ _, x => x.bits
  | .half, x => x.bits
  | .single, x => x.bits
  | .double, x => x.bits
  | .extended, x => x.toBits
  | .decimal _, x => x

theorem width_pos (a : Scalar) : 0 < a.width := by
  cases a <;> simp only [width] <;> try decide
  · cases ‹WordSize› <;> decide
  · cases ‹Bcd› <;> decide

theorem byte_aligned (a : Scalar) : 8 ∣ a.width := by
  cases a <;> simp only [width] <;> try decide
  · cases ‹WordSize› <;> decide
  · cases ‹Bcd› <;> decide

end Scalar

/-- A diagram's storage slots. In a scalar SIMD view only slot zero is active. -/
structure Layout where
  scalar : Scalar
  slots : Nat
  lowOnly : Bool := false
  deriving DecidableEq, Repr

namespace Layout

def bits (l : Layout) : Nat := l.scalar.width * l.slots

def active (l : Layout) : Nat := if l.lowOnly then min 1 l.slots else l.slots

theorem lanes (l : Layout) : Packed l.bits l.scalar.width :=
  ⟨l.scalar.width_pos, ⟨l.slots, rfl⟩⟩

theorem bytes (l : Layout) : Packed l.bits 8 :=
  ⟨by decide, dvd_trans l.scalar.byte_aligned l.lanes.divides⟩

/-- Raw typed access includes inactive slots. No validation, normalization or arithmetic. -/
def get (l : Layout) (s : Signedness) (x : BitVec l.bits) (i : l.lanes.Index) :
    l.scalar.Storage s :=
  l.scalar.ofBits s (l.lanes.get x i)

def put (l : Layout) (s : Signedness) (x : BitVec l.bits) (i : l.lanes.Index)
    (y : l.scalar.Storage s) : BitVec l.bits :=
  l.lanes.put x i (l.scalar.toBits s y)

def pack (l : Layout) (s : Signedness) (f : l.lanes.Index → l.scalar.Storage s) : BitVec l.bits :=
  l.lanes.pack (fun i => l.scalar.toBits s (f i))

end Layout
end Silmaril.X86.Datatype
