module

public import Silmaril.Dwarf.Location.Pieces.Defs

/-! # Separate GNU view pairs for bounded DWARF 5 location descriptions -/

@[expose] public section

namespace Silmaril.Dwarf.Location.GnuViews

open Wire (Cursor)

/-- The logical source state can advance while the machine PC stays fixed. -/
structure Point where
  pc : Nat
  view : Nat
  deriving Repr, DecidableEq

def Point.Before (p q : Point) : Prop :=
  p.pc < q.pc ∨ (p.pc = q.pc ∧ p.view < q.view)
  deriving Decidable

structure Row where
  first : Point
  stop : Point
  expr : Cursor

/-- Half-open in lexicographic (address, view) order. -/
def Row.Contains (r : Row) (p : Point) : Prop :=
  ¬ p.Before r.first ∧ p.Before r.stop
  deriving Decidable

def Row.block (r : Row) : Span × Cursor := (⟨r.first.pc, r.stop.pc⟩, r.expr)

inductive Error where
  | wire (cause : Wire.Error)
  | decode (cause : DecodeError)
  | evaluation (cause : Control.Error)
  | extraViews | reversed | offsetArray | badStart | missingView | wrongPC | largeView
  deriving DecidableEq, Repr

/-- Exact positional correspondence. Two fields belong to every bounded
row, including equal address endpoints. No bytes remain after the last pair. -/
inductive Binds : Cursor → ByteLists.Blocks → List Row → Prop
  | done {c} (endPos : c.pos = c.limit) : Binds c [] []
  | pair {c mid rest a b lo hi expr bs rs}
      (first : ByteLists.lebDigits c a mid) (last : ByteLists.lebDigits mid b rest)
      (ordered : ¬ Point.Before ⟨hi, b⟩ ⟨lo, a⟩) (tail : Binds rest bs rs) :
      Binds c ((⟨lo, hi⟩, expr) :: bs) (⟨⟨lo, a⟩, ⟨hi, b⟩, expr⟩ :: rs)

/-- Read a view slice of independently established extent. Supply the
unfiltered blocks from resolveRows. Base changes and defaults consume no pair. -/
def readPairs (c : Cursor) : ByteLists.Blocks → Except Error (List Row)
  | [] => if c.pos = c.limit then .ok [] else .error .extraViews
  | (span, expr) :: bs => do
    let (a, mid) ← (Wire.uleb c).mapError .wire
    let (b, rest) ← (Wire.uleb mid).mapError .wire
    let row : Row := ⟨⟨span.lo, a⟩, ⟨span.hi, b⟩, expr⟩
    if row.stop.Before row.first then throw .reversed
    return row :: (← readPairs rest bs)

end Silmaril.Dwarf.Location.GnuViews
