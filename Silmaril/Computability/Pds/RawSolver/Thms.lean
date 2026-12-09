module

public import Silmaril.Computability.Pds.RawSolver.Defs
public import Silmaril.Computability.Pds.PackSolver.Thms
public import Silmaril.Computability.Pds.Preflight.Thms
public import Silmaril.Computability.Pds.RawClass.Thms
import Silmaril.Proofs.Computability.Pds.RawSolver

/-!
# The raw PDS solver: what it decides

* **Rejection** (`rawSolver_reject`). Every raw list the validator rejects halts answering
  `false`, within the validator's own polynomial `Clause.clBound |bs|`. That covers odd, truncated,
  malformed and trailing input, and input that decodes to a query failing `Checker.valid`.
* **A valid query** (`rawSolver_valid`). The validator, then the packer with its on-machine
  normalization of repeated declarations (`Pack.norm_run`, which on a valid query is
  `Normalize.normQuery`) and its assembly, then the handoff, the prepared query machine on the
  shared normalized frame (`Normalize.normalized_reaches`) and the answer read. It halts with the
  **exact** reachability answer within `2 ^ (1024 * (|bs| + 1))` transitions.
* **`Task.rawSolver`** (`task_rawSolver`). The machine halts within that clock on **every** raw
  list, with exactly `rawReach bs`. Through the representation bridge, the represented language
  is in the repository's `EXPTIME` (`exptime_rawReach`), unconditionally.

No hardness is claimed.
-/

public section

namespace Silmaril.Computability.Pds.RawSolver

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.Pds.RawClass
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.Preflight
open Silmaril.Computability.UniformHaltingClock

/-- The solver starts where the preflight starts, `wProgram`'s stacks empty. -/
theorem initList_rawSolver (bs : List Bool) :
    Turing.initList rawSolver.tm (bs.map rawSolver.inputSymbol)
      = frontCfg (Turing.initList (preflight packDown) bs) Store.wStart (fun _ => []) :=
  Proofs.Computability.Pds.RawSolver.initList_rawSolver bs

/-- **The clock covers the whole charge**: the validator's polynomial, the packer's cubic charge
and two transitions, and the prepared query's single exponential in a frame at most half the
input. -/
theorem total_le (m n a b c : Nat) (ha : a ≤ Clause.clBound m) (hb : b ≤ 50 * (m + 1) ^ 3)
    (hn : 2 * n ≤ m + 12) (hc : c ≤ 2 ^ (129 * (n + 1)) + 2) :
    a + b + c ≤ rawClock.exponentialBudget m :=
  Proofs.Computability.Pds.RawSolver.total_le m n a b c ha hb hn hc

/-- **Everything the validator rejects, the solver rejects**, in the validator's own count. -/
theorem rawSolver_reject {bs : List Bool} (hc : Clause.clLang bs = false) :
    ∃ steps, RawReturns rawSolver bs false steps ∧ steps ≤ Clause.clBound bs.length :=
  Proofs.Computability.Pds.RawSolver.rawSolver_reject hc

/-- **The whole solver on a valid query**, repeated declarations included. -/
theorem rawSolver_valid {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧
      (result = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_valid h hv

/-- **The decision, on every raw list**: within the clock, with exactly `rawReach bs`. -/
theorem rawSolver_decides (bs : List Bool) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧ (result = true ↔ rawReach bs) :=
  Proofs.Computability.Pds.RawSolver.rawSolver_decides bs

/-- **`Task.rawSolver`**: one fixed finite TM2 program, started on the raw bits, decides
`rawReach` on every raw list within `2 ^ (1024 * (|bs| + 1))` transitions. -/
theorem task_rawSolver : Task.rawSolver :=
  Proofs.Computability.Pds.RawSolver.task_rawSolver

/-- **The represented raw reachability language is in `EXPTIME`**, unconditionally. -/
theorem exptime_rawReach : Complexity.EXPTIME .binary (natLanguage rawReach) :=
  exptime_rawReach_of task_rawSolver

end Silmaril.Computability.Pds.RawSolver

end
