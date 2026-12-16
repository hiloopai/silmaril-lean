module

public import Silmaril.Dwarf.Names.Folding.Ranges

/-! # DWARF 5 §§6.1.1.4.5 and 7.33. Simple folding followed by DJB on UTF-8 octets. -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Folding

def Range.Covers (r : Range) (i : Nat) : Prop :=
  r.first ≤ i ∧ i ≤ r.last ∧ (i - r.first) % r.stride = 0
  deriving Decidable

def Range.image (r : Range) (i : Nat) : Nat := r.target + (i - r.first)

/-- Semantic mapping by table membership. Unlisted scalars retain their value. -/
def Maps (rs : List Range) (i j : Nat) : Prop :=
  (∃ r ∈ rs, r.Covers i ∧ j = r.image i) ∨ (j = i ∧ ∀ r ∈ rs, ¬r.Covers i)

def search (i : Nat) : List Range → Nat
  | [] => i
  | r :: rs =>
    if i < r.first then i
    else if r.Covers i then r.image i else search i rs

def simple (ch : Char) : Char := Char.ofNat (search ch.toNat ranges)

def fold (s : String) : String := String.ofList (s.toList.map simple)

def step (h : Nat) (b : UInt8) : Nat := (33 * h + b.toNat) % 2^32

/-- The input excludes the terminator. Reject malformed UTF-8 and embedded NULs. -/
def hash? (bs : List UInt8) : Option Nat :=
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | none => none
  | some s =>
    if 0 ∉ bs ∧ s.toUTF8.data.toList = bs then
      some ((fold s).toUTF8.data.toList.foldl step 5381)
    else none

/-- Polynomial on unsigned octets before reducing to 32 bits. -/
def polynomial (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => polynomial (33 * acc + b.toNat) bs

def HasHash (bs : List UInt8) (h : Nat) : Prop :=
  0 ∉ bs ∧ ∃ s : String, s.toUTF8.data.toList = bs ∧
    h = polynomial 5381 (fold s).toUTF8.data.toList % 2^32

end Silmaril.Dwarf.Names.Folding
