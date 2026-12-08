module

public import Silmaril.Machine.MemoryModel.ScTso.Defs
public import Silmaril.Machine.MemoryModel.ScTso.Thms

/-! # SC/TSO behaviour sets and refinement

Re-exports the word-granular SC and TSO behaviour sets, their refinement
(`sc_refines_tso : scBehSet ≤ tsoBehSet`), the infinite-execution lift
(`sc_inf_to_tso`), and the store-buffering witness for strict inclusion.

Depends on: `Machine.BehSet` (complete lattice), `Machine.InfTrace` (infinite
executions and `EventStream` seam), `Raw.X86.MemoryModel.TSO`.
-/
