module

public import Silmaril.Dwarf.Location.GnuViews.Pairs.Defs

/-! # Selecting all copies at an independently supplied logical program point -/

@[expose] public section

namespace Silmaril.Dwarf.Location.GnuViews

open Wire (Cursor)

structure Locals where
  ctx : Context
  rows : List Row
  fallback : Option Cursor

def Locals.Applies (ls : Locals) (p : Point) (c : Cursor) : Prop :=
  (∃ r ∈ ls.rows, r.Contains p ∧ r.expr = c) ∨
  ((∀ r ∈ ls.rows, ¬ r.Contains p) ∧ ls.fallback = some c)

/-- At fixed view v, the first eligible integer PC is one greater
than the endpoint PC if v precedes that endpoint's view. These are
mathematical cut points. Addition never wraps at the address limit. -/
def Point.cut (p : Point) (v : Nat) : Nat := if v < p.view then p.pc + 1 else p.pc

def Row.atView (r : Row) (v : Nat) : Span := ⟨r.first.cut v, r.stop.cut v⟩

/-- A PC-only plan specialized to one view. Never reuse it at a different view. -/
def Locals.atView (ls : Locals) (v : Nat) : Pieces.Locals :=
  ⟨ls.ctx, ls.rows.map (fun r => (r.atView v, r.expr)), ls.fallback⟩

def Locals.select (ls : Locals) (p : Point) : List Cursor :=
  (ls.atView p.view).select p.pc

/-- Missing context is inconclusive. Never guess view zero from a PC. -/
def Locals.check (ls : Locals) (context : Option Point) (frames : Locations)
    (scope : List Span) (m : Machine) (base fuel : Nat) (e : Expected) : Except Error Bool :=
  match context with
  | none => .error .missingView
  | some p =>
    if p.pc ≠ m.pc then .error .wrongPC
    else if p.view ≥ 2 ^ 64 then .error .largeView
    else (Pieces.checkAtPC (ls.atView p.view) frames scope m base fuel e).mapError .evaluation

/-- Pointwise truth given the correct view, independent frame, scope,
source bit pattern and optional physical layout. -/
def Locals.TrueAt (ls : Locals) (p : Point) (frames : Locations)
    (scope : List Span) (m : Machine) (base fuel : Nat) (e : Expected) : Prop :=
  p.pc = m.pc ∧ p.view < 2 ^ 64 ∧ ls.ctx.size = m.size ∧ m.pc < m.size.modulus ∧
    (∃ s ∈ scope, s.Contains m.pc) ∧
    (∃ f, frames.Applies m.pc f) ∧ (∀ f, frames.Applies m.pc f → f.frameBase m = .ok base) ∧
    (∃ c, ls.Applies p c) ∧ ∀ c, ls.Applies p c →
      ∃ l, Pieces.Parsed ls.ctx c l ∧ Pieces.TrueWithin l m (some base) fuel e

end Silmaril.Dwarf.Location.GnuViews
