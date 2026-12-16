module

public import Silmaril.Dwarf.Location.Lists.Defs

/-! # Structure of a resolved DWARF range list after removing empty entries -/

@[expose] public section

namespace Silmaril.Dwarf.Location

def Span.Disjoint (a b : Span) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

def ValidRanges (size : Size) (rs : List Span) : Prop :=
  (∀ r ∈ rs, r.lo < r.hi ∧ r.hi < size.modulus) ∧ rs.Pairwise Span.Disjoint

def separated : List Span → Bool
  | a :: b :: tail => a.hi ≤ b.lo && separated (b :: tail)
  | _ => true

/-- Check adjacent pairs after sorting. The caller retains the original producer order. -/
def validRanges (size : Size) (rs : List Span) : Bool :=
  rs.all (fun r => r.lo < r.hi && r.hi < size.modulus) &&
    separated (rs.mergeSort (fun a b => a.lo ≤ b.lo))

def covers (rs : List Span) (pc : Nat) : Bool :=
  rs.any (fun s => decide (s.Contains pc))

/-- Extensional scope correspondence with independently supplied IR ranges. -/
def SameScope (reported actual : List Span) : Prop :=
  ∀ pc, (∃ s ∈ reported, s.Contains pc) ↔ (∃ s ∈ actual, s.Contains pc)

/-- Coverage can change only at a low or high endpoint. Check both lists,
allowing adjacent spans, reordering and different subdivisions. -/
def sameScope (reported actual : List Span) : Bool :=
  let agree pc := covers reported pc == covers actual pc
  agree 0 && (reported ++ actual).all (fun s => agree s.lo && agree s.hi)

end Silmaril.Dwarf.Location
