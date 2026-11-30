module

public import Silmaril.Semantics.Brookes.Divergence.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Defs

/-! # Divergence observations at the typed SC iteration boundary -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Logic.BrookesSC
open Silmaril.Semantics.Brookes.Divergence

/-- The SC instruction generators, with silent identity and visible atomic steps.
Reads and writes are visible even when they leave the store unchanged. -/
def instruction : (op : Instr) → value (instrSrc op) → Round Store (value (instrTrg op))
  | .identity, a => Round.pure a
  | .load thread, _ =>
      Round.atomic fun s t a => Concrete.Store.step (.load thread .scAtomic ()) s = some (a, t)
  | .store thread, a =>
      Round.atomic fun s t r => Concrete.Store.step (.store thread .scAtomic () a) s = some (r, t)
  | .acquire thread, _ =>
      Round.atomic fun s t r => Concrete.Store.step (.acquire thread ()) s = some (r, t)
  | .release thread, _ =>
      Round.atomic fun s t r => Concrete.Store.step (.release thread ()) s = some (r, t)

/-- Interpret the seed and body at the same value types and with the same
feedback convention as the SC instance of the LetParIter evaluator. -/
def evalIter {A B : SCType} (seed : Round Store (value A))
    (body : value A → Round Store (value (coprod B A))) :
    Machine Store (Option (value B ⊕ value A)) (value B) :=
  Machine.iterate seed body

end Silmaril.Isotope.BrookesLetParIter.Divergence
