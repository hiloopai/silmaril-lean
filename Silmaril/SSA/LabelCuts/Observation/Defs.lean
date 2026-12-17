module

public import Silmaril.SSA.LabelCuts.Defs
public import Silmaril.SSA.BasePreservation.Coarse.Thms

/-! # A cut that cannot be compressed to one stoup congruence -/

@[expose] public noncomputable section
namespace SSA.LabelCuts.Observation
open Ref SSA.Std BasePreservation BaseStructure Escape
open Coarse (Data)

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The sole parameter is the key of a cell pointing to itself. -/
abbrev cell : Assn (model N) [Addr] := pt (.var .z) (Weakening.ptr .z)

abbrev entry : LTyR (model N) [Addr] (.arr .unit) := .arr .unit (cell N).wk .none

/-- Return the pointer to the parameter on an empty heap. -/
abbrev exit : LTyR (model N) [Addr] (.arr Data) := .arr Data (Weakening.result N) .one

/-- Observe that the cell holds some pointer, then read and free it. -/
def observed : RTm (model N) [Addr] (.arr Data) (.lab (.arr .unit)) :=
  .lam (Coarse.inspect N .z).wk

/-- Read and free directly. -/
def direct : RTm (model N) [Addr] (.arr Data) (.lab (.arr .unit)) :=
  .lam (Weakening.load .z).wk

/-- Ignore the supplied pointer and pass the pointer to the parameter. -/
def constant : RTm (model N) [Addr] (.arr Data) (.lab (.arr Data)) :=
  .lam (.app .stoup (Weakening.ptr (.s .z)))

end SSA.LabelCuts.Observation
