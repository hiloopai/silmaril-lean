module

public import CompilesToExamples.Explorer.C2C.RunArgs
import CompilesToExamples.Explorer.C2C.SumRuns
import CompilesToExamples.Explorer.C2C.DoubleRun
import CompilesToExamples.Explorer.C2C.OperandRuns

/-!
# C ⇒ C translations of `add3`: evaluated runs and refutations

Each function's Core, from its canonical entry with the arguments `1, 2, 3`, has a forced run
(every state one successor) halting with a defined integer; `cbv` evaluates it and the kernel
checks the evaluation. The evaluations live in separate modules so that the Explorer can
replay them in parallel. Each proof module is an explicit target in `replay.sh`:

| function | `add3(1, 2, 3)` |
| --- | --- |
| `CompilesToExamples.Straight.add3Fn` | 6 |
| `add3ReassocFn` | 6 |
| `add3DoubleFn` | 12 |
| `add3OperandFn` | 4 |
| `add3DropFn` | 3 |

The three buggy translations are refuted (`¬ CanonicalRefines add3Fn _`): the doubled
result, the wrong operand and the dropped operand. `add3_reassoc` agrees on this tuple; its
equivalence (every tuple) is not proved. `add3_op` (`s - c`) is not decided: its Core run is not
evaluated here, so its status stays unknown.
-/

namespace CompilesToExamples.Explorer.C2C

open Silmaril.Project.Shapes.CompilesTo

/-- **Refuted**: `add3DoubleFn` is not a translation of `add3` (on `add3(1, 2, 3)` it returns 12, `add3`
returns 6). -/
public theorem double_refuted : ¬ CanonicalRefines CompilesToExamples.Straight.add3Fn add3DoubleFn :=
  CanonicalRefines.refuted_of_ends _ _ args123 source_run double_run (by decide)

/-- **Refuted**: `add3OperandFn` is not a translation of `add3` (on `add3(1, 2, 3)` it returns 4, `add3`
returns 6). -/
public theorem operand_refuted : ¬ CanonicalRefines CompilesToExamples.Straight.add3Fn add3OperandFn :=
  CanonicalRefines.refuted_of_ends _ _ args123 source_run operand_run (by decide)

/-- **Refuted**: `add3DropFn` is not a translation of `add3` (on `add3(1, 2, 3)` it returns 3, `add3`
returns 6). -/
public theorem drop_refuted : ¬ CanonicalRefines CompilesToExamples.Straight.add3Fn add3DropFn :=
  CanonicalRefines.refuted_of_ends _ _ args123 source_run drop_run (by decide)

end CompilesToExamples.Explorer.C2C
