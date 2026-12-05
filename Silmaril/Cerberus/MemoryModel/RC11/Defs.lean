module

public import Silmaril.Cerberus.Memory.Defs
public import Silmaril.Machine.MemoryModel.Axiomatic.Thms

/-!
# Cerberus RC11 scalar test graphs

This module targets Cerberus's `backend/bmc/rc11.cat` at commit
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a).
The corresponding event construction is in
[`backend/bmc/bmc_conc.ml`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml).

The ported fragment has scalar event IDs, thread and sequencing labels, explicit
initial writes, one reads-from source per read, per-location modification order, and
from-reads witnesses.  The checks are named `noThinAir` and `coherent`, with separate
fault reporting in `Graph.checkFaults`.  The event constructors correspond to the
scalar load/store primitives emitted by `bmc_conc.ml`.

The first cases are relaxed store buffering.  Both-zero is admitted by the RC11
fragment and rejected by the explicit SC order.  This module does not represent range
overlap, unspecified values, guarded symbolic events, dependence, mixed-size accesses,
fences, or RMW atomicity.  Cerberus's full BMC, Cat parsing, institution integration,
and SMT encoding remain follow-up seams.
-/

@[expose] public section

namespace Silmaril.Cerberus.MemoryModel.RC11

open Silmaril.Cerberus
open Silmaril.Machine.MemoryModel.Axiomatic

/-- Translation of Cerberus's memory-order tags into graph annotations. -/
def mode : MemoryOrder → Mode
  | .na => .na
  | .seqCst => .seqCst
  | .relaxed => .relaxed
  | .release => .release
  | .acquire => .acquire
  | .consume => .acquire
  | .acqRel => .acqRel

/-- Event identifiers for the relaxed store-buffering case.

`0` and `1` are initialization writes for `x` and `y`.  `2;3` is thread 0's
`x := 1; r0 := y`, and `4;5` is thread 1's `y := 1; r1 := x`.
-/
def sbEvent : Fin 6 → Event
  | ⟨0, _⟩ => ⟨0, 0, .write, 0, 0, .relaxed, true⟩
  | ⟨1, _⟩ => ⟨0, 0, .write, 1, 0, .relaxed, true⟩
  | ⟨2, _⟩ => ⟨0, 0, .write, 0, 1, .relaxed, false⟩
  | ⟨3, _⟩ => ⟨0, 1, .read, 1, 0, .relaxed, false⟩
  | ⟨4, _⟩ => ⟨1, 0, .write, 1, 1, .relaxed, false⟩
  | ⟨5, _⟩ => ⟨1, 1, .read, 0, 0, .relaxed, false⟩

/-- The program-order edges of the two-thread test. -/
def sbPo : BRel 6 := fun a b =>
  decide ((a.val = 2 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5))

/-- Both reads take their value from the corresponding initialization write. -/
def sbRf : BRel 6 := fun a b =>
  decide ((a.val = 1 ∧ b.val = 3) ∨ (a.val = 0 ∧ b.val = 5))

/-- Per-location modification order, with initialization before the thread write. -/
def sbCo : BRel 6 := fun a b =>
  decide ((a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 4))

/-- From-reads edges in the both-zero witness. -/
def sbFr : BRel 6 := fun a b =>
  decide ((a.val = 3 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 2))

def sbGraph : Graph 6 := ⟨sbEvent, sbPo, sbRf, sbCo⟩
def sbWitness : Graph.Witness sbGraph := ⟨sbFr⟩

/-- Cerberus's scalar RC11 case represented by this graph. -/
def sbRC11 : Prop := sbGraph.rc11 sbWitness

end Silmaril.Cerberus.MemoryModel.RC11
