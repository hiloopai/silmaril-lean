# Instruction plans for SysV AMD64

MachineIR translates instructions to sequential effects and checks them
against the x86 model. It uses [Neel Krishnaswami’s SSA calculi](../../../../NOTICES/KrishnaswamiSSA/README.md)
from *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The machine models, plans and proofs are Silmaril work.

## Choose an import

Under `Silmaril.Machine.MachineIR`, use a `.Defs` import for execution
or `.Thms` for proofs and certificates.

| Module | Successful translation | Correctness theorem |
| --- | --- | --- |
| [Plan.Integer](Integer/Thms.lean) | `summarize` builds an `Effect` from the entry core, with continuations for memory operations | `summarize_sound` |
| [Plan.Scalar](Scalar/Thms.lean) | `summarize?` builds a floating-point formula that computes a fault or parallel assignments | `summarize?_sound` |
| [Plan.Vector](Vector/Thms.lean) | `summarize` builds a SIMD effect that computes one register or memory write | `summarize_sound` |
| [Dispatch](../Dispatch/Thms.lean) | `fromBytes` compiles an exact slice, keeps BIR or tries integer, vector, then scalar | `fromBytes_sound` |

The equality covers the whole result, including faults. A missing plan
lets `Dispatch.step` use the original operation. A runtime stop never
tries another plan. Fetch and validation still precede execution.

```lean
module
import Silmaril.Machine.MachineIR.Dispatch.Thms

open Silmaril.Machine.MachineIR

example {op : Op} {p : Dispatch.Summary} (h : Dispatch.summarize op = some p) :
    p.eval = op.eval :=
  Dispatch.summarize_sound h

example (t : Table) : Dispatch.step t = checkedStep (lookup t) :=
  Dispatch.step_eq t
```

## Completed external calls

[External](../External/Thms.lean) takes a symbol resolver from the caller.
Its bounded libc profile uses a single arena and a request ceiling of
2,147,483,391 bytes. The [allocation relation](../../Allocation/Defs.lean)
takes the ceiling and type of the independent object history as parameters.
`External.History` retains the allocation table and uses `Unit` for the
independent history. [`Allocation.reframe_iff`](../../Allocation/Thms.lean)
proves that erasing that history preserves and reflects steps when the
history stays unchanged. `External.grant_frame` protects unrelated tokens.
Lifting a completed call still requires evidence about the callee's memory
footprint and concrete storage.

The [SQLite profile](../SQLite.lean) supplies its own PLT offsets.
[Client checks](../Checks.lean) attach an arbitrary SQLite object history
to a grant. [Backend checks](../Dispatch/Checks.lean) reject transitive SQL
imports and exercise all four translations and a truncated instruction.

```sh
lake --wfail build +Silmaril.Machine.MachineIR.Dispatch.Checks
```
