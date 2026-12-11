module

/-! # Contiguous fields, numbered from the least significant bit -/

@[expose] public section

namespace Silmaril.Bitfield

/-- A nonempty interval [lo, lo+n) inside a word. -/
structure Slice (w n : Nat) where
  lo : Nat
  positive : 0 < n
  fits : lo + n ≤ w
  deriving DecidableEq, Repr

namespace Slice

variable {w n m : Nat} (s : Slice w n)

/-- Convenience for literal offsets and widths. -/
def ofNat (lo n : Nat) (positive : 0 < n := by decide) (fits : lo + n ≤ w := by decide) :
    Slice w n := ⟨lo, positive, fits⟩

def read (x : BitVec w) : BitVec n := x.extractLsb' s.lo n

def mask : BitVec w := (BitVec.allOnes n).setWidth w <<< s.lo

def write (x : BitVec w) (v : BitVec n) : BitVec w :=
  (x &&& ~~~s.mask) ||| (v.setWidth w <<< s.lo)

def Disjoint (t : Slice w m) : Prop :=
  s.lo + n ≤ t.lo ∨ t.lo + m ≤ s.lo

instance (t : Slice w m) : Decidable (s.Disjoint t) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Slice

/-- Omission from a partial description makes no claim of reservation. -/
inductive Role where
  | named (name : String)
  | reserved
  | unlisted
  deriving Repr, DecidableEq

structure Span where
  role : Role
  lo : Nat
  size : Nat
  deriving Repr, DecidableEq

def covers (w next : Nat) : List Span → Bool
  | [] => next == w
  | s :: rest =>
    s.lo == next && s.size > 0 && s.lo + s.size ≤ w && covers w (s.lo + s.size) rest

structure Layout (w : Nat) where
  spans : List Span
  complete : covers w 0 spans = true

def Layout.reservedMask {w : Nat} (layout : Layout w) : BitVec w :=
  layout.spans.foldl (fun acc s =>
    if s.role = .reserved then acc ||| ((BitVec.allOnes s.size).setWidth w <<< s.lo)
    else acc) 0

/-- Laws for the native Boolean and bounded shift operations used below.
    A Fin index rules out the modulo-width shifts of machine integers. -/
class Native (α : Type) (w : outParam Nat) where
  bits : α → BitVec w
  word : BitVec w → α
  bits_word : ∀ v, bits (word v) = v
  word_bits : ∀ x, word (bits x) = x
  band : α → α → α
  bor : α → α → α
  bxor : α → α → α
  bnot : α → α
  shl : α → Fin w → α
  shr : α → Fin w → α
  bits_and : ∀ x y, bits (band x y) = bits x &&& bits y
  bits_or : ∀ x y, bits (bor x y) = bits x ||| bits y
  bits_xor : ∀ x y, bits (bxor x y) = bits x ^^^ bits y
  bits_not : ∀ x, bits (bnot x) = ~~~bits x
  bits_shl : ∀ x i, bits (shl x i) = bits x <<< i.val
  bits_shr : ∀ x i, bits (shr x i) = bits x >>> i.val

namespace Native

attribute [simp] bits_word word_bits bits_and bits_or bits_xor bits_not bits_shl bits_shr

variable {α : Type} {w n : Nat} [Native α w]

def start (s : Slice w n) : Fin w :=
  ⟨s.lo, by have := s.positive; have := s.fits; omega⟩

/-- Shift all ones by w - n, which is zero for a full-width slice.
    This avoids shifting by the word width or computing a power in Nat. -/
def lowMask (s : Slice w n) : α :=
  shr (bnot (word 0)) ⟨w - n, by have := s.positive; have := s.fits; omega⟩

def mask (s : Slice w n) : α := shl (lowMask s) (start s)

/-- Right-aligned zero-extended field, in the same machine type as the input. -/
def extract (x : α) (s : Slice w n) : α := band (shr x (start s)) (lowMask s)

/-- Only the low n bits of v enter the word. -/
def replace (x : α) (s : Slice w n) (v : α) : α :=
  bor (band x (bnot (mask s))) (shl (band v (lowMask s)) (start s))

def test (x : α) (i : Fin w) : Bool := (bits (shr x i)).getLsbD 0

def put (x : α) (i : Fin w) (v : Bool) : α :=
  replace (n := 1) x ⟨i, by decide, i.isLt⟩ (word ((BitVec.ofBool v).setWidth w))

end Native

instance : Native UInt8 8 where
  bits := UInt8.toBitVec
  word := UInt8.ofBitVec
  bits_word _ := rfl
  word_bits _ := rfl
  band := (· &&& ·)
  bor := (· ||| ·)
  bxor := (· ^^^ ·)
  bnot := (~~~·)
  shl x i := x <<< UInt8.ofNat i.val
  shr x i := x >>> UInt8.ofNat i.val
  bits_and _ _ := rfl
  bits_or _ _ := rfl
  bits_xor _ _ := rfl
  bits_not _ := rfl
  bits_shl x i := by rw [UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; congr 1; simp
  bits_shr x i := by rw [UInt8.toBitVec_shiftRight, BitVec.ushiftRight_eq']; congr 1; simp

instance : Native UInt16 16 where
  bits := UInt16.toBitVec
  word := UInt16.ofBitVec
  bits_word _ := rfl
  word_bits _ := rfl
  band := (· &&& ·)
  bor := (· ||| ·)
  bxor := (· ^^^ ·)
  bnot := (~~~·)
  shl x i := x <<< UInt16.ofNat i.val
  shr x i := x >>> UInt16.ofNat i.val
  bits_and _ _ := rfl
  bits_or _ _ := rfl
  bits_xor _ _ := rfl
  bits_not _ := rfl
  bits_shl x i := by rw [UInt16.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; congr 1; simp
  bits_shr x i := by rw [UInt16.toBitVec_shiftRight, BitVec.ushiftRight_eq']; congr 1; simp

instance : Native UInt32 32 where
  bits := UInt32.toBitVec
  word := UInt32.ofBitVec
  bits_word _ := rfl
  word_bits _ := rfl
  band := (· &&& ·)
  bor := (· ||| ·)
  bxor := (· ^^^ ·)
  bnot := (~~~·)
  shl x i := x <<< UInt32.ofNat i.val
  shr x i := x >>> UInt32.ofNat i.val
  bits_and _ _ := rfl
  bits_or _ _ := rfl
  bits_xor _ _ := rfl
  bits_not _ := rfl
  bits_shl x i := by rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; congr 1; simp
  bits_shr x i := by rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']; congr 1; simp

instance : Native UInt64 64 where
  bits := UInt64.toBitVec
  word := UInt64.ofBitVec
  bits_word _ := rfl
  word_bits _ := rfl
  band := (· &&& ·)
  bor := (· ||| ·)
  bxor := (· ^^^ ·)
  bnot := (~~~·)
  shl x i := x <<< UInt64.ofNat i.val
  shr x i := x >>> UInt64.ofNat i.val
  bits_and _ _ := rfl
  bits_or _ _ := rfl
  bits_xor _ _ := rfl
  bits_not _ := rfl
  bits_shl x i := by rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']; congr 1; simp
  bits_shr x i := by rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']; congr 1; simp

end Silmaril.Bitfield
