module

import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction
open Silmaril.Semantics.Brookes.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction.Regression

example : eta.machine.SilentDivergence eta.entry (state 0 none) [] :=
  (unit_eta_silent _).1

example : folded.machine.SilentDivergence folded.entry (state 0 (some true)) [] :=
  (unit_eta_silent _).2

example : eta.completed = folded.completed :=
  unit_eta_completed

private def purePar : Parallel.Derivation Instr (.nil : Ctx Unit SCType) .nil
    (.par (.let₁ .unit (.bv 0)) .unit : LetParIter.Tm Unit Instr 0) (product unit unit) :=
  .par (.let₁ .unit .bv) .unit

example (s : Store) :
    let p := lower purePar PUnit.unit PUnit.unit
    ¬ Nonempty (p.machine.InfiniteRun p.entry s) :=
  pure_lower_no_infinite purePar (.par (.let₁ .unit .bv) .unit) PUnit.unit PUnit.unit s
