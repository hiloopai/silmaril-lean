module

public import Silmaril.Dwarf.Location.ByteLists.Entries.Defs

/-! # Terminated lists and reachable list starts in a packed payload -/

@[expose] public section

namespace Silmaril.Dwarf.Location.ByteLists

open Wire (Cursor)

structure RawList where
  rows : List Change
  fallback : Option Cursor

/-- Every production ends with a terminator. A default can occur only at
the end. Expression blocks are opaque at the grammar layer. -/
inductive Encoded (v : Version) (s : Size) : Cursor → RawList → Cursor → Prop
  | stop {c r} (endCode : RecordBytes v s c .stop r) : Encoded v s c ⟨[], none⟩ r
  | defaultLoc {c block m r} (last : RecordBytes v s c (.defaultLoc block) m)
      (endCode : RecordBytes v s m .stop r) : Encoded v s c ⟨[], some block⟩ r
  | more {c item m rows fallback r} (head : RecordBytes v s c (.change item) m)
      (tail : Encoded v s m ⟨rows, fallback⟩ r) :
      Encoded v s c ⟨item :: rows, fallback⟩ r

/-- A start is reached by consuming zero or more complete lists from a
known origin. `at` is still required to encode a list at lookup time. -/
inductive Boundary (v : Version) (s : Size) : Cursor → Cursor → Prop
  | here (c) : Boundary v s c c
  | past {c prior mid dst} (list : Encoded v s c prior mid) (forward : c.pos < mid.pos)
      (later : Boundary v s mid dst) : Boundary v s c dst

/-- Read one list without resolving indices or evaluating expressions. -/
def scan (v : Version) (s : Size) : Nat → List Change → DecodeM RawList
  | 0, _ => throw (.wire .truncated)
  | n + 1, acc => do
    match ← readRecord v s with
    | .stop => return ⟨acc.reverse, none⟩
    | .defaultLoc block =>
      match ← readRecord v s with
      | .stop => return ⟨acc.reverse, some block⟩
      | .defaultLoc _ => throw .duplicateDefault
      | .change _ => throw .misplacedDefault
    | .change row => scan v s n (row :: acc)

def readList (v : Version) (s : Size) : DecodeM RawList :=
  fun c => scan v s c.remaining [] c

structure Located where
  start : Cursor
  list : RawList
  rest : Cursor

def Located.Spec (v : Version) (s : Size) (origin : Cursor) (target : Nat)
    (l : Located) : Prop :=
  Boundary v s origin l.start ∧ l.start.pos = target ∧ Encoded v s l.start l.list l.rest

/-- A byte budget bounds the number of preceding lists. Do not scan the
suffix after the selected list. -/
def locate (v : Version) (s : Size) (target : Nat) : Nat → Cursor → Except DecodeError Located
  | 0, _ => .error .badIndex
  | n + 1, c =>
    if target < c.pos ∨ target ≥ c.limit then .error .badIndex
    else match readList v s c with
    | .error e => .error e
    | .ok (ls, rest) =>
      if target = c.pos then .ok ⟨c, ls, rest⟩
      else if rest.pos ≤ c.pos ∨ target < rest.pos then .error .badIndex
      else locate v s target n rest

end Silmaril.Dwarf.Location.ByteLists
