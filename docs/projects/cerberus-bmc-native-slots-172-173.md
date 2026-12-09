# Elaborating the two installed bindings for parent 1281

Use the unchanged pinned capture from [parent 1281](cerberus-bmc-parent-1281.md).
After splitting the v4 packet, run
`python3 tools/cerberus-bmc/test-native-slots-172-173.py PATH_TO_SPLIT_PACKET`.
The tool checks the scoped replay before checking the elaboration. The four
negative controls rename each of the same-sort constants in turn or change the
provenance literal; scoped replay alone does not require these exact names or
literal, but the elaboration rejects those substitutions.

| Slot / formula ref | Checked lowering |
| --- | --- |
| 172 / 633 | Built-in pointer equality: pointer ref 631 equals allocated constructor 0 (ref 632) on the ordered operands `1` (ref 78) and address ref 625 |
| 173 / 634 | Built-in pointer equality: alias ref 294 equals the **same** pointer ref 631 |

`Native.check` verifies the exact expanded terms, constructor operand refs,
PNVI schemas and typed declaration profiles. `elaborated172` and `elaborated173`
map two ground formulas into the same packet-indexed UFLIA signature as the
[7513 cut](cerberus-bmc-lower-7513.md). The reduct copies the ambient carriers
and applies the ambient operations on their original input tuples. It does not
replace any symbol by a new independent assignment. `ambient172` and
`ambient173` use `Uflia.Model.eval_map` and standard Int literals and equality
to prove the two ambient satisfaction equivalences, with **no datatype premise**.

The separate `Coherent` record requires pointer and address projections and
preservation of the checked allocated operation. `assignment` then proves that
the three pointer operands evaluate to their projected ambient values in one
replay assignment. `projected_nonnull` uses this preservation to run the
already-checked parent: it assumes the *two elaborated assertions hold in one
ambient model* and constructor coherence. Only the three relevant constant
assignments are installed in the replay model. It does not assert coherence of
the rest of the datatype, relate the proof-only null constant to an ambient
operation, or construct a model of the installed query. Deriving the premises
from a native interpretation of the tracked query remains separate work.

## Interface for the parent-2 branch

Reuse the packet-indexed typed head identity and `Model.eval_map` pattern for
proof-relevant UFLIA inputs, and keep scoped hypotheses and computed asserted
support separate. An overlapping head such as pointer ref 631 is one ambient
operation, not reintroduced per input or per branch. When composing different
cuts, use one ambient interpretation and one compatible datatype projection;
local changes to a replay assignment in this cut do not justify reads of
other inputs. Proof-only datatype heads, sorts outside UFLIA (including
arrays), and effective tracker activation need separate interpretation and
checks when a dependency calls for them. The 55-leaf native inventory remains
diagnostic, not checked support for the false root.
