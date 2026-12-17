module

public import Silmaril.Dwarf.Location.GnuViews.Selection.Defs
public import Silmaril.Dwarf.Location.RangeLists.Header.Defs

/-! # GNU DWARF 5 adjacent view streams and their location lists -/

@[expose] public section

namespace Silmaril.Dwarf.Location.GnuViews

open Wire (Cursor)

/-- One nonempty view stream immediately followed by its terminated
location list. Adjacency is a framing restriction of this reader. -/
def Packet (ctx : Context) (initial : Option Nat) (c : Cursor) (listPos : Nat)
    (ls : Locals) (rest : Cursor) : Prop :=
  ctx.version = .v5 ∧ c.pos < listPos ∧ ls.ctx = ctx ∧ ∃ views list raw bs,
    Wire.Partition c views list (listPos - c.pos) ∧
    ByteLists.Encoded .v5 ctx.size list raw rest ∧ ByteLists.Rows ctx initial raw.rows bs ∧
    Binds views bs ls.rows ∧ ls.fallback = raw.fallback

def packet (ctx : Context) (initial : Option Nat) (c : Cursor) (listPos : Nat) :
    Except Error (Locals × Cursor) :=
  if ctx.version ≠ .v5 then .error (.decode .wrongVersion)
  else if c.pos ≥ listPos then .error .badStart
  else do
    let (views, list) ← (Wire.take (listPos - c.pos) c).mapError .wire
    let (raw, rest) ← (ByteLists.readList .v5 ctx.size list).mapError .decode
    let blocks ← (ByteLists.resolveRows ctx initial raw.rows).mapError .decode
    let rows ← readPairs views blocks
    return (⟨ctx, rows, raw.fallback⟩, rest)

/-- The caller supplies the framing of earlier lists. Ordinary lists
need no split. Paired lists name the first byte after their view stream. -/
inductive Prior where
  | ordinary
  | paired (listPos : Nat)

inductive Prefix (ctx : Context) (initial : Option Nat) : Cursor → List Prior → Cursor → Prop
  | nil (c) : Prefix ctx initial c [] c
  | ordinary {c raw mid ps dst} (list : ByteLists.Encoded .v5 ctx.size c raw mid)
      (tail : Prefix ctx initial mid ps dst) : Prefix ctx initial c (.ordinary :: ps) dst
  | paired {c pos ls mid ps dst} (pair : Packet ctx initial c pos ls mid)
      (tail : Prefix ctx initial mid ps dst) : Prefix ctx initial c (.paired pos :: ps) dst

def advance (ctx : Context) (initial : Option Nat) (c : Cursor) :
    List Prior → Except Error Cursor
  | [] => .ok c
  | .ordinary :: ps => do
    let (_, mid) ← (ByteLists.readList .v5 ctx.size c).mapError .decode
    advance ctx initial mid ps
  | .paired pos :: ps => do
    let (_, mid) ← packet ctx initial c pos
    advance ctx initial mid ps

/-- Inputs after DIE validation. Both offsets are absolute within the
same relocated .debug_loclists section. No attributes are inferred. -/
structure Input where
  ctx : Context
  format : Wire.Format
  src : Cursor
  views : Wire.Offset
  locations : Wire.Offset
  initial : Option Nat := none
  prior : List Prior := []

def Bound (s : Input) (ls : Locals) (rest : Cursor) : Prop :=
  s.views.sectionId = .loclists ∧ s.locations.sectionId = .loclists ∧ ∃ t next start,
    RangeLists.Header s.ctx .locations s.src t next ∧ t.format = s.format ∧
    t.offsets.remaining = 0 ∧ Prefix s.ctx s.initial t.lists s.prior start ∧
    start.pos = s.views.value ∧ Packet s.ctx s.initial start s.locations.value ls rest

/-- Check the contribution header and the complete prefix up to the
requested pair. Return a cursor past the list. The suffix is untouched. -/
def decode (s : Input) : Except Error (Locals × Cursor) := do
  if s.views.sectionId ≠ .loclists ∨ s.locations.sectionId ≠ .loclists then
    throw (.decode .wrongSection)
  let (t, _) ← (readTable s.ctx .locations s.src).mapError .decode
  if t.format ≠ s.format then throw (.decode .badWidth)
  if t.offsets.remaining ≠ 0 then throw .offsetArray
  let c ← advance s.ctx s.initial t.lists s.prior
  if c.pos ≠ s.views.value then throw .badStart
  packet s.ctx s.initial c s.locations.value

end Silmaril.Dwarf.Location.GnuViews
