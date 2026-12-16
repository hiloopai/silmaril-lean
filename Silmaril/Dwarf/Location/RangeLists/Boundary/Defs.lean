module

public import Silmaril.Dwarf.Location.RangeLists.Directory.Defs

/-! # Check all declared starts, allowing unordered, repeated or separated lists -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

open Wire (Cursor)

def Complete (s : Input) (kind : ListKind) (c r : Cursor) : Prop :=
  match kind with
  | .ranges => ∃ rs, Encoded s.ctx s.initial c rs r
  | .locations => ∃ ls, ByteLists.Encoded s.ctx.version s.ctx.size c ls r

def endAt (s : Input) (kind : ListKind) (c : Cursor) : Except DecodeError Cursor :=
  match kind with
  | .ranges => do return (← readSpans s.ctx s.initial c).2
  | .locations => do return (← ByteLists.readList s.ctx.version s.ctx.size c).2

/-- Every declared start parses through its own terminator. No declared
start is strictly inside any such list. Unclaimed gaps stay uninterpreted. -/
def Separate (s : Input) (kind : ListKind) (d : Directory) : Prop :=
  ∀ i ∈ d.starts, ∃ c r, At d.payload i c ∧ Complete s kind c r ∧
    ∀ j ∈ d.starts, j ≤ i ∨ r.pos ≤ j

def checkStarts (s : Input) (kind : ListKind) (d : Directory) :
    List Nat → Except DecodeError Unit
  | [] => .ok ()
  | i :: is => do
    let c ← seek d.payload i
    let r ← endAt s kind c
    if d.starts.all (fun j => decide (j ≤ i ∨ r.pos ≤ j)) then checkStarts s kind d is
    else throw .badIndex

def Boundary (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) : Prop :=
  Declared s kind ref d ∧ d.target.pos ∈ d.starts ∧ Separate s kind d

/-- Check section identity, contribution grammar, offset digits, membership
and separation. Repeated offsets may alias an entire list. -/
def lookup (s : Input) (kind : ListKind) (ref : ListRef) : Except DecodeError Directory := do
  let d ← directory s kind ref
  if d.target.pos ∉ d.starts then throw .badIndex
  checkStarts s kind d d.starts
  return d

end Silmaril.Dwarf.Location.RangeLists
