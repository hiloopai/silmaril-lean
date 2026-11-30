module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Ordinary formal generating series for the binary lambda bit counts. -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

/-- The paper's `S_m`, indexed by total bit length in a context of `m` binders. -/
def series (m : Nat) : PowerSeries ℚ := PowerSeries.mk fun n => count m n

/-- The paper's `S_∞`, indexed by total bit length with unrestricted free indices. -/
def seriesAll : PowerSeries ℚ := PowerSeries.mk fun n => countAll n

/-- The variable contribution before the two-bit shift. At index `n`, the
one-based variable `n + 1` contributes exactly when it fits in the context. -/
def variableSeries (m : Nat) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n < m then 1 else 0

/-- With unrestricted indices a variable contributes at every index before the shift. -/
def variableSeriesAll : PowerSeries ℚ := PowerSeries.mk fun _ => 1

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
