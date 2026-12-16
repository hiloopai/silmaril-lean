module

public import Silmaril.Dwarf.Location.Pieces.Decode.Defs
public import Silmaril.Dwarf.Location.Lists.Defs

/-! # Select every applicable piecewise location at an independently supplied PC -/

@[expose] public section

namespace Silmaril.Dwarf.Location.Pieces

open Wire (Cursor)
open Control (Error)

structure Locals where
  ctx : Context
  entries : List (Span × Cursor)
  fallback : Option Cursor

def Locals.select (ls : Locals) (pc : Nat) : List Cursor :=
  let hits := ls.entries.filter fun row => decide (row.1.Contains pc)
  if hits.isEmpty then ls.fallback.toList else hits.map Prod.snd

def Locals.Applies (ls : Locals) (pc : Nat) (c : Cursor) : Prop :=
  (∃ row ∈ ls.entries, row.1.Contains pc ∧ row.2 = c) ∨
  ((∀ row ∈ ls.entries, ¬ row.1.Contains pc) ∧ ls.fallback = some c)

/-- Decode only active blocks. Failure in any active copy propagates even
when an earlier copy disagrees with the expected observation. -/
def checkBlocks (ctx : Context) (m : Machine) (base fuel : Nat) (e : Expected) :
    List Cursor → Except Error Bool
  | [] => .ok true
  | c :: cs => do
    let l ← readLocal ctx c
    let ok ← check l m (some base) fuel e
    let rest ← checkBlocks ctx m base fuel e cs
    return ok && rest

/-- The scope, frame address, source value and allocation layout come
from the client. Frame claims use the released straight-line profile. -/
def checkAtPC (ls : Locals) (frames : Locations) (scope : List Span) (m : Machine)
    (base fuel : Nat) (e : Expected) : Except Error Bool :=
  if ls.ctx.size ≠ m.size then .error (.fault .invalidWidth)
  else if m.pc ≥ m.size.modulus then .error (.fault .addressOverflow)
  else if scope.any (fun s => decide (s.Contains m.pc)) then
    let fs := frames.select m.pc
    let cs := ls.select m.pc
    if fs.isEmpty || cs.isEmpty then .ok false
    else do
      let ok ← (verifyCopies (fun f => (f.frameBase m).map (· == base)) fs).mapError .fault
      if ok then checkBlocks ls.ctx m base fuel e cs else return false
  else .ok false

def AtPC (ls : Locals) (frames : Locations) (scope : List Span) (m : Machine)
    (base fuel : Nat) (e : Expected) : Prop :=
  ls.ctx.size = m.size ∧ m.pc < m.size.modulus ∧ (∃ s ∈ scope, s.Contains m.pc) ∧
    (∃ f, frames.Applies m.pc f) ∧ (∀ f, frames.Applies m.pc f → f.frameBase m = .ok base) ∧
    (∃ c, ls.Applies m.pc c) ∧ ∀ c, ls.Applies m.pc c →
      ∃ l, Parsed ls.ctx c l ∧ TrueWithin l m (some base) fuel e

end Silmaril.Dwarf.Location.Pieces
