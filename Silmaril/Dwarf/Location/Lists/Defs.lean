module

public import Silmaril.Dwarf.Location.Observation.Defs

/-! # PC selection and local correspondence for resolved DWARF lists -/

@[expose] public section

namespace Silmaril.Dwarf.Location

/-- Addresses are absolute after resolving the CU base and list base changes. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def Span.Contains (s : Span) (pc : Nat) : Prop :=
  s.lo ≤ pc ∧ pc < s.hi
  deriving Decidable

structure Binding where
  range : Span
  desc : Description

/-- A default is used only when no bounded entry applies. -/
structure Locations where
  entries : List Binding := []
  fallback : Option Description := none

def Locations.single (d : Description) : Locations := { fallback := some d }

/-- Preserve all simultaneous locations, including explicit empty descriptions. -/
def Locations.select (ls : Locations) (pc : Nat) : List Description :=
  let hits := ls.entries.filter (fun b => decide (b.range.Contains pc))
  if hits.isEmpty then ls.fallback.toList else hits.map Binding.desc

/-- Declarative membership, independent of the implementation of list lookup. -/
def Locations.Applies (ls : Locations) (pc : Nat) (d : Description) : Prop :=
  (∃ b ∈ ls.entries, b.range.Contains pc ∧ b.desc = d) ∨
  ((∀ b ∈ ls.entries, ¬ b.range.Contains pc) ∧ ls.fallback = some d)

/-- A full local value must be available in scope, and every claimed copy
must agree. An empty set of observations never discharges this obligation. -/
def AtPCTrue (scope : List Span) (ls : Locations) (m : Machine)
    (fb : Option Nat) (e : Expected) : Prop :=
  m.pc < m.size.modulus ∧ (∃ s ∈ scope, s.Contains m.pc) ∧
    (∃ d, ls.Applies m.pc d) ∧
    ∀ d, ls.Applies m.pc d → LocalTrue d m fb e

/-- Check every copy. A missing machine input is preserved even if another
copy already disagrees. -/
def verifyCopies (m : Machine) (fb : Option Nat) (e : Expected) :
    List Description → Except Fault Bool
  | [] => .ok true
  | d :: ds => do
    let here ← verify d m fb e
    let rest ← verifyCopies m fb e ds
    return here && rest

def verifyAtPC (scope : List Span) (ls : Locations) (m : Machine)
    (fb : Option Nat) (e : Expected) : Except Fault Bool :=
  if m.pc ≥ m.size.modulus then .error .addressOverflow
  else if scope.any (fun s => decide (s.Contains m.pc)) then
    let ds := ls.select m.pc
    if ds.isEmpty then .ok false else verifyCopies m fb e ds
  else .ok false

/-- Uniform semantic contract for a client with its own reachable states and
independent frame, source value and optional allocation layout. -/
def Corresponds {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (scope : List Span)
    (frame : Description) (ls : Locations) : Prop :=
  ∀ s, live s → frame.frameBase (machine s) = .ok (base s) ∧
    AtPCTrue scope ls (machine s) (some (base s)) (expected s)

end Silmaril.Dwarf.Location
