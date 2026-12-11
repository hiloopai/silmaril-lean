module

public import Silmaril.Prelude.Bytes.Defs

/-! # Full-page observations of partial byte sources

A consumer sees one-based page numbers and either a complete byte list or failure.
Size is supplied externally, so a header can be read before selecting a page size.
Size zero admits no pages. No padding, reserved-byte removal or I/O is implicit.
-/

@[expose] public section
namespace Silmaril

abbrev PageRead := Nat → Option (List UInt8)

namespace PageRead

universe u v

class ByteSource (α : Type u) where
  byte? : α → Nat → Option UInt8

/-- Optional byte length of the exposed address space. Density is a separate law. -/
class Extent (α : Type u) where
  length : α → Nat

variable {α : Type u} {β : Type v}

def Dense [ByteSource α] [Extent α] (src : α) : Prop :=
  ∀ i, (ByteSource.byte? src i).isSome ↔ i < Extent.length src

instance : ByteSource (Nat → Option UInt8) := ⟨id⟩
instance : ByteSource (List UInt8) := ⟨fun xs i => xs[i]?⟩
instance : Extent (List UInt8) := ⟨List.length⟩
instance : ByteSource ByteArray := ⟨fun xs i => xs[i]?⟩
instance : Extent ByteArray := ⟨ByteArray.size⟩
instance : ByteSource KBytes := ⟨KBytes.get?⟩
instance : Extent KBytes := ⟨KBytes.len⟩

/-- Zero-based, all-or-nothing read. The empty request succeeds at every offset. -/
def readExact? [ByteSource α] (src : α) (offset count : Nat) : Option (List UInt8) :=
  (List.range' offset count).mapM (ByteSource.byte? src)

def ofReader (size : Nat) (byte? : Nat → Option UInt8) : PageRead := fun number =>
  if size = 0 ∨ number = 0 then none
  else readExact? byte? ((number - 1) * size) size

/-- Minimal projection for sources that may only expose whole pages. -/
class Source (α : Type u) where
  pages : Nat → α → PageRead

/-- Low priority fallback. A page-only adapter can enforce its own logical bounds. -/
instance (priority := low) ofByteSource [ByteSource α] : Source α :=
  ⟨fun size src => ofReader size (ByteSource.byte? src)⟩

abbrev ofList (size : Nat) (xs : List UInt8) : PageRead := Source.pages size xs
abbrev ofByteArray (size : Nat) (xs : ByteArray) : PageRead := Source.pages size xs

/-- Every success agrees with one fixed partial byte image. Failures may hide bytes. -/
def Agrees (size : Nat) (r : PageRead) (byte? : Nat → Option UInt8) : Prop :=
  ∀ number bs, r number = some bs → ofReader size byte? number = some bs

def Consistent (size : Nat) (r : PageRead) : Prop :=
  ∃ byte?, Agrees size r byte?

/-- The same byte image witnesses every supported width, including overlapping requests. -/
class LawfulSource (α : Type u) [Source α] : Prop where
  agrees : ∀ src : α, ∃ byte?, ∀ size, Agrees size (Source.pages size src) byte?

instance [ByteSource α] : @LawfulSource α ofByteSource where
  agrees src := ⟨ByteSource.byte? src, fun _ _ _ h => h⟩

/-- Exact number of readable pages in a dense prefix. It says nothing about trailing bytes. -/
def HasCount (r : PageRead) (count : Nat) : Prop :=
  ∀ number, (r number).isSome ↔ 0 < number ∧ number ≤ count

def Equiv (r s : PageRead) : Prop := ∀ number, r number = s number

/-- Cross-representation equality of all page observations, including failure. -/
class Equivalent [Source α] [Source β] (size : Nat) (a : α) (b : β) : Prop where
  equiv : Equiv (Source.pages size a) (Source.pages size b)

end PageRead
end Silmaril
