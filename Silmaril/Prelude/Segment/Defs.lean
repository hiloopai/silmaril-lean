module

public import Silmaril.Prelude.PossibleString.Basic

@[expose] public section

namespace Silmaril.PossibleString

universe u
variable {α : Type u}

/-- A bundled total stream. Its singleton point is deterministic at every coordinate. -/
structure Total (α : Type u) where
  get : Nat → α

namespace Total

def point (s : Total α) : Point α := fun i => {s.get i}
def toList (s : Total α) (length : Nat) : List α :=
  List.ofFn (fun i : Fin length => s.get i)
def prefixList (s : Total α) (length : Nat) : List α := s.toList length
def prefixPoint (s : Total α) (length : Nat) : Point α :=
  fun i => if i < length then s.point i else ∅
end Total

/-- A finite exact segment, with an explicit origin, length, and payload. -/
@[ext] structure Segment (α : Type u) where
  start : Nat
  len : Nat
  get : Fin len → α

namespace Segment

def interval (s : Segment α) : Set Nat := Set.Ico s.start (s.start + s.len)
def point (s : Segment α) : Point α :=
  fun i => if h : s.start ≤ i ∧ i < s.start + s.len then
    {s.get ⟨i - s.start, by omega⟩}
  else ∅
def read? (s : Segment α) (i : Nat) : Option α :=
  if h : s.start ≤ i ∧ i < s.start + s.len then
    some (s.get ⟨i - s.start, by omega⟩)
  else none

def toList (s : Segment α) : List α := List.ofFn s.get
def ofList (start : Nat) (values : List α) : Segment α :=
  ⟨start, values.length, fun i => values.get i⟩
def restrict (p : Point α) (start len : Nat) : Point α :=
  fun i => if start ≤ i ∧ i < start + len then p i else ∅
structure Sparse (p : Point α) where
  start : Nat
  len : Nat
  inside : support p ⊆ Set.Ico start (start + len)
def Sparse.point {p : Point α} (s : Sparse p) : Point α := restrict p s.start s.len
def segmentSupport (s : Segment α) : Set Nat := support s.point
def toByteArray (s : Segment UInt8) : ByteArray := ⟨Array.ofFn s.get⟩
def ofByteArray (start : Nat) (bytes : ByteArray) : Segment UInt8 :=
  ⟨start, bytes.size, fun i => bytes.data[i.1]⟩
end Segment
end Silmaril.PossibleString
