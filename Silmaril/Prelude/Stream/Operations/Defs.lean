module

public import Init.Data.List.OfFn
public import Init.Data.Ord.UInt
public import Silmaril.Prelude.BinTree.Defs

/-! # Finite stream operations

Offsets and counts are in units of the element type (bits for `Bool`, bytes for `UInt8`).
Concatenation, take and drop use the ordinary list semantics. A slice clips at EOF.
Writes preserve the destination length and clip to the destination. Copies also clip to the
source, and read the original source throughout, including for overlapping self-copies.
Search returns an absolute offset, or `none` on a miss. Comparison is lexicographic on the
two clipped windows, with a proper prefix ordered first. A count of zero selects an empty window.
-/

@[expose] public section

namespace Silmaril.Streams

universe u

/-- The amount of a requested window that is available. -/
def clippedCount (length start count : Nat) : Nat := min count (length - start)

/-- The common extent of the source and destination windows. -/
def copyCount (dstLength dstStart srcLength srcStart count : Nat) : Nat :=
  clippedCount dstLength dstStart (clippedCount srcLength srcStart count)

/-- The left subtree's unit count. An empty or one-unit input stays entirely on the left. -/
def splitLeftLength (length : Nat) : Nat :=
  if 1 < length then BinTree.leftLeaves length else length

namespace ListOps

variable {α : Type u}

/-- The clipped half-open window starting at `start`. -/
def slice (xs : List α) (start count : Nat) : List α :=
  (xs.drop start).take count

/-- Replace a destination window by a snapshot of the available source window. -/
def memcpy (dst : List α) (dstStart : Nat) (src : List α) (srcStart count : Nat) : List α :=
  let n := copyCount dst.length dstStart src.length srcStart count
  dst.take dstStart ++ slice src srcStart n ++ dst.drop (dstStart + n)

/-- Fill the available destination window. -/
def memset (dst : List α) (start count : Nat) (value : α) : List α :=
  let n := clippedCount dst.length start count
  dst.take start ++ List.replicate n value ++ dst.drop (start + n)

/-- Return the absolute offset of the first matching unit in the clipped window. -/
def memchr [BEq α] (xs : List α) (start count : Nat) (value : α) : Option Nat :=
  ((slice xs start count).findIdx? (· == value)).map (start + ·)

/-- Compare the two clipped windows in unit order. -/
def memcmp [Ord α] (xs : List α) (start : Nat) (ys : List α) (otherStart count : Nat) :
    Ordering :=
  List.compareLex compare (slice xs start count) (slice ys otherStart count)

def split (xs : List α) : List α × List α :=
  let k := splitLeftLength xs.length
  (xs.take k, xs.drop k)

end ListOps

/-- A finite indexed view. Only the indices below `length` are observed. -/
structure Indexed (α : Type u) where
  length : Nat
  get : Nat → α

namespace Indexed

variable {α : Type u}

def ofList [Inhabited α] (xs : List α) : Indexed α :=
  ⟨xs.length, fun i => xs[i]?.getD default⟩

def toList (xs : Indexed α) : List α :=
  List.ofFn fun i : Fin xs.length => xs.get i

def get? (xs : Indexed α) (i : Nat) : Option α :=
  if i < xs.length then some (xs.get i) else none

theorem length_toList (xs : Indexed α) : xs.toList.length = xs.length :=
  List.length_ofFn

theorem getElem?_toList (xs : Indexed α) (i : Nat) : xs.toList[i]? = xs.get? i := by
  simp [toList, get?, List.getElem?_ofFn]

/-- Read the observed unit, using the type's default at EOF (false for bits, zero for bytes). -/
def getD [Inhabited α] (xs : Indexed α) (i : Nat) : α :=
  (xs.get? i).getD default

def cat (xs ys : Indexed α) : Indexed α :=
  ⟨xs.length + ys.length, fun i => if i < xs.length then xs.get i else ys.get (i - xs.length)⟩

def take (xs : Indexed α) (count : Nat) : Indexed α :=
  ⟨min count xs.length, xs.get⟩

def drop (xs : Indexed α) (count : Nat) : Indexed α :=
  ⟨xs.length - count, fun i => xs.get (count + i)⟩

def slice (xs : Indexed α) (start count : Nat) : Indexed α :=
  (xs.drop start).take count

/-- Replace from `start` using a finite indexed view, clipping at the destination end. -/
def overwrite (dst : Indexed α) (start : Nat) (replacement : Indexed α) : Indexed α :=
  ⟨dst.length, fun i =>
    if start ≤ i ∧ i - start < replacement.length then replacement.get (i - start) else dst.get i⟩

def memcpy (dst : Indexed α) (dstStart : Nat) (src : Indexed α) (srcStart count : Nat) :
    Indexed α :=
  dst.overwrite dstStart (src.slice srcStart count)

def memset (dst : Indexed α) (start count : Nat) (value : α) : Indexed α :=
  dst.overwrite start ⟨count, fun _ => value⟩

def memchr [BEq α] (xs : Indexed α) (start count : Nat) (value : α) : Option Nat :=
  ((xs.slice start count).toList.findIdx? (· == value)).map (start + ·)

def memcmp [Ord α] (xs : Indexed α) (start : Nat) (ys : Indexed α) (otherStart count : Nat) :
    Ordering :=
  List.compareLex compare (xs.slice start count).toList (ys.slice otherStart count).toList

/-- Compute the boundary from the length alone, then form two indexed views in constant space. -/
def split (xs : Indexed α) : Indexed α × Indexed α :=
  let k := splitLeftLength xs.length
  (xs.take k, xs.drop k)

/-- Equivalence of exactly the observed prefixes, including their lengths. -/
def prefixSetoid (α : Type u) : Setoid (Indexed α) where
  r x y := x.toList = y.toList
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

end Indexed

/-- Finite indexed views modulo equality of the observed prefix. -/
def Observed (α : Type u) := Quotient (Indexed.prefixSetoid α)

namespace Observed

variable {α : Type u}

def ofIndexed (xs : Indexed α) : Observed α :=
  Quotient.mk _ xs

def toList (xs : Observed α) : List α :=
  Quotient.liftOn xs Indexed.toList (fun _ _ h => h)

def ofList [Inhabited α] (xs : List α) : Observed α :=
  ofIndexed (Indexed.ofList xs)

def length (xs : Observed α) : Nat :=
  Quotient.liftOn xs Indexed.length fun a b h => by
    simpa only [Indexed.length_toList] using congrArg List.length
      (show a.toList = b.toList from h)

def get? (xs : Observed α) (i : Nat) : Option α :=
  Quotient.liftOn xs (fun s => s.get? i) fun a b h => by
    simpa only [Indexed.getElem?_toList] using congrArg (fun l : List α => l[i]?)
      (show a.toList = b.toList from h)

/-- The canonical indexed view, with the default unit at EOF. -/
def toIndexed [Inhabited α] (xs : Observed α) : Indexed α :=
  ⟨xs.length, fun i => (xs.get? i).getD default⟩

def cat [Inhabited α] (xs ys : Observed α) : Observed α :=
  ofIndexed (xs.toIndexed.cat ys.toIndexed)

def take [Inhabited α] (xs : Observed α) (count : Nat) : Observed α :=
  ofIndexed (xs.toIndexed.take count)

def drop [Inhabited α] (xs : Observed α) (count : Nat) : Observed α :=
  ofIndexed (xs.toIndexed.drop count)

def slice [Inhabited α] (xs : Observed α) (start count : Nat) : Observed α :=
  ofIndexed (xs.toIndexed.slice start count)

def memcpy [Inhabited α] (dst : Observed α) (dstStart : Nat) (src : Observed α)
    (srcStart count : Nat) : Observed α :=
  ofIndexed (dst.toIndexed.memcpy dstStart src.toIndexed srcStart count)

def memset [Inhabited α] (dst : Observed α) (start count : Nat) (value : α) : Observed α :=
  ofIndexed (dst.toIndexed.memset start count value)

def memchr [Inhabited α] [BEq α] (xs : Observed α) (start count : Nat) (value : α) : Option Nat :=
  xs.toIndexed.memchr start count value

def memcmp [Inhabited α] [Ord α] (xs : Observed α) (start : Nat) (ys : Observed α)
    (otherStart count : Nat) : Ordering :=
  xs.toIndexed.memcmp start ys.toIndexed otherStart count

/-- Split at the tree boundary, without enumerating either prefix. -/
def split [Inhabited α] (xs : Observed α) : Observed α × Observed α :=
  let parts := xs.toIndexed.split
  (ofIndexed parts.1, ofIndexed parts.2)

end Observed

end Silmaril.Streams
