module

/-! # Ordered byte layouts of x86 saved state -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage

/-- Classification does not impose a zero check. That belongs to a particular reader. -/
inductive Role where
  | value | reserved | padding | software | unspecified
  deriving Repr, DecidableEq

structure Field where
  name : String
  size : Nat
  role : Role := .value
  deriving Repr, DecidableEq

def fields (width : Nat) (names : List String) : List Field :=
  names.map fun name => { name, size := width }

/-- Contiguous fields in increasing byte order. Any holes must be explicit. -/
structure Layout where
  alignment : Nat
  fields : List Field
  deriving Repr, DecidableEq

def Layout.size (l : Layout) : Nat := (l.fields.map Field.size).sum

def Layout.spans (l : Layout) : List (Nat × Field) := go 0 l.fields
where
  go (off : Nat) : List Field → List (Nat × Field)
    | [] => []
    | f :: fs => (off, f) :: go (off + f.size) fs

def Layout.find? (l : Layout) (name : String) : Option (Nat × Field) :=
  l.spans.find? fun s => s.2.name == name

def Layout.aligned (l : Layout) (address : Nat) : Bool :=
  l.alignment != 0 && address % l.alignment == 0

/-- Distinct layouts index distinct images, even at equal size.
Byte zero is least significant. Nothing is normalized. -/
structure Image (l : Layout) where
  bits : BitVec (8 * l.size)
  deriving DecidableEq

end Silmaril.Machine.ArchFragment.X86.StateImage
