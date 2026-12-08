module

public import Silmaril.Machine.InfTrace.Defs
public import Silmaril.Machine.InfTrace.Thms

/-! # Infinite labeled machine executions

Re-exports `InfRuns` (coherent state/step witness for infinite executions),
`EventStream` (the shared stream seam for UB-trace and memory-model analyses),
and the conservativity / splice / lift theorems from `Thms`.

See `Machine.BehSet` for the behaviour-set complete lattice, and
`Machine.MemoryModel.ScTso` for the SC/TSO refinement example.
-/
