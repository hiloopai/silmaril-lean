# Preservation from exported BNIL

Run `./tools/bnil-varint/ninja/check.sh` at the repository root with the pinned
Lean toolchain and `sha256sum`. The isolated Lake package checks both
[fixture hashes](../fixtures/PROVENANCE.md), builds the importer and the proof
closure with warnings as errors, [audits the axioms](Audit.lean) and runs the
[fixture and mutation tests](Test.lean). No Binary Ninja installation is needed.

## The theorem boundary

[`checkedImport tier root`](../NinjaImport.lean) decodes a source `Ninja.Lift`
from the selected JSON tier, runs the [ordinary importer](../Import.lean) on
the same value and compares **every constructor and field** of its program
with the translation of the lift. Equality uses Lean's derived `DecidableEq`.
The separate safety check includes the disjointness of load temporaries from
source slots, a fact absent from the output tree. The ordinary importer remains
available to replay. Its success alone does not establish this certificate.

The ordinary importer gives registers, flags and SSA variables distinct
kinds of keys. The implicit frame uses the register key for RSP. Loads append
anonymous slots that no named lookup can select. The source decoder maintains
its own string table and checks canonical SSA identifiers independently.

The [source language](../../../Silmaril/Machine/BNIL/Ninja/Defs.lean) starts at
decoded operands and CFGs. The [decoder](../NinjaDecode.lean) shares JSON
primitives, tier filtering, slot interning, ABI and target lookup, and SSA
validation with the importer. It decodes binary operations separately, scans
the LLIL tape in order and retains nested loads, register writes and return
linkage. The source evaluator never reads the emitted program. Both languages
use the same word arithmetic (`mask`, `signExtend`, `evalBinary`), byte map,
access checks and event representation.

| Result | What Lean establishes |
| --- | --- |
| [`slot_spec`, `freshLoad_spec`](../NinjaSound.lean) | A named lookup selects the requested key. Each load allocates a new anonymous slot. Both preserve all earlier entries. |
| [`exec_iff`, `outcomes_sound`](../../../Silmaril/Machine/BNIL/Ninja/Thms.lean) | A finite source invocation is equivalent to finding its outcome with some block bound. A completed search for a list gives an `Execs` derivation. |
| [`checkedImport_spec`](../NinjaSound.lean) | A returned pair is exactly the separate decoder result and the real `importTier` result, with safety and tree equality. |
| [`checkedImport_run`, `checkedImport_sound`](../NinjaSound.lean) | For any valid layout, initial state, ABI arguments and finite source derivation, every sufficiently large core budget produces the same outcome. A single bound suffices for the whole invocation list. |
| [`checkedImport_targets`](../NinjaSound.lean) | From an empty initial state, [joint translation soundness](../../../Silmaril/Proofs/Machine/BNIL/TranslationSound.lean) gives the [SailIR and VeIR observations](../../../Silmaril/Proofs/Machine/BNIL/Ninja/Backends.lean), subject to successful VeIR lowering, `calls.length * sourceFuel ≤ cap` and its target fuel bound. |

The simulation [relates slots](../../../Silmaril/Proofs/Machine/BNIL/Ninja/Scalar.lean)
outside scratch, [selects phis](../../../Silmaril/Proofs/Machine/BNIL/Ninja/Phi.lean)
from the entry snapshot and [charges](../../../Silmaril/Proofs/Machine/BNIL/Ninja/Run.lean)
one target step per emitted statement and exit. It derives the exclusion of
instruction exhaustion from the source operations. Normal completion preserves
the exact return words, memory map including initialization, and chronological
tagged events. The backends expose bytes in layout order. On a memory fault
the core and SailIR give the same error, and VeIR decodes a set trap flag with
other fields unspecified. Faults discard the partial state.

Missing arguments, locals read before definition, invalid control and
insufficient search budget yield no witness. An undefined value can pass through
a phi without being read. There is no claim that all inputs terminate or that
every core fault reflects a source fault. Each theorem concerns one tier at a
time. Agreement between tiers, machine-code lifting, SDK execution, serialization
and native backend execution lie outside this result.

## Export contract and evidence

The [Binary Ninja overview](https://docs.binary.ninja/dev/bnil-overview.html)
describes a tree language and the analyses between levels. The API references
below are pinned to Vector 35's [`775c3b5`][api]. They document public operand
shapes and operations. The archive identifies SDK 6.0.10905, but the exporter
is unavailable. We cannot verify how it mapped that SDK's objects to JSON or
establish that the cited API revision is the exact SDK build.

* **Registers and flags.** [RegisterInfo][reg] includes `extend`. The JSON
  contains only parent, offset and size. We assume x86-64 register semantics
  and check a table of low slices. Only 32-bit zero-extending and full 64-bit
  writes are admitted, with no RSP writes. The API names [temporary flags][temp]
  `cond:N` and allows [implicit writes][setreg]. We treat `cond:0` as a
  one-bit temporary. We assume all relevant flag effects are represented by
  explicit assignments and comparisons. LLIL branch targets are instruction
  indices. Falling through a block boundary is a jump.
* **ABI.** Function order and arity come from [the adapter](../Import.lean).
  Supply raw 64-bit arguments in RDI, RSI order (RDI alone for length), or
  SSA parameter order, then the incoming frame address. Reads mask to their
  stated width. Direct tail transfers preserve the frame argument, memory and
  trace, with fresh locals. [RET][ret] jumps to an address and [POP][pop]
  reads and adjusts the stack. We require exactly `RET(POP.q)` and assume
  valid external linkage. The observation excludes that read, stack adjustment
  and control destination, and returns the low 32 bits of RAX. SSA returns
  one 32- or 64-bit expression at its exported width.
* **HLIL normalization.** [Native HLIL SSA][native] includes structured loops,
  `HLIL_VAR_INIT_SSA`, `HLIL_ASSIGN_MEM_SSA` and `HLIL_DEREF_SSA`. The source
  model consumes the export's explicit edges and normalized operations such
  as `SET_VAR_SSA`, `STORE_SSA` and `LOAD_SSA`. We trust the conversion of
  structured control and expressions to this CFG.
* **Phi inputs.** [MLIL][mlphi] and [HLIL][hlphi] expose lists of source
  variables or memory versions. The exporter supplies the predecessor keys.
  The importer checks edge coverage and rejects a locally defined scalar phi
  input when a path to the selected predecessor bypasses its definition.
  These checks cannot distinguish two available operands. The proof preserves
  the association in the supplied JSON. Faithful association with the SDK
  lists and general SSA dominance remain exporter assumptions.
* **Widths.** Checks cover canonical identifiers, unique definitions, and
  widths traced back from reads through phis to assignments and parameters.
  Only the low byte is supported for a field. Some unused MLIL phis mix
  widths or have unbound version-zero inputs. No width is inferred for a
  dead destination.
* **Memory.** [LOAD_SSA][loadssa], [STORE_SSA][storessa] and [memory phis][mlphi]
  carry version operands. `validateSSA` checks unique publications, current
  versions at reads and writes, incoming memory-phi edges, joins, reachable
  coverage and tail inputs. The semantics takes one current byte image after
  this check. It assumes the annotations describe that image, with stack aliases
  and address-of offsets relative to incoming RSP. It does not prove a persistent
  version-store model or the exporter's alias analysis.
* **Evaluation order and laziness.** The API describes [loads and stores][mem]
  and [bitwise AND and OR][bitwise]. We assume strict, left-to-right operand
  evaluation within each executed instruction. Both operands are evaluated if
  the first succeeds, even if its value determines the result. An embedded load
  occurs once at its tree position and can fault even under `0 AND x`. Only
  the selected CFG successor executes. A store evaluates its pure address,
  then its payload, then checks the write and updates memory. A failing
  payload load takes precedence over an invalid destination. The API signatures
  alone do not establish this ordering. We assume the exporter preserved
  conditional evaluation with CFG edges and introduced no lazy or speculative
  reads. The checked subset allows one load at most per assignment or store
  payload, with pure addresses and exits. Accesses are little-endian, must
  fit one region and require initialized bytes on reads. Ordinary calls,
  non-immediate or out-of-range shifts and nesting beyond 64 levels are excluded.

[api]: https://github.com/Vector35/binaryninja-api/tree/775c3b5eed8598217b20e1087afe7aa092a9b4b1
[reg]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/architecture.py#L585-L599
[temp]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/lowlevelil.py#L171-L180
[setreg]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/lowlevelil.py#L4346-L4363
[ret]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/lowlevelil.py#L5577-L5587
[pop]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/lowlevelil.py#L4546-L4561
[native]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/binaryninjacore.h#L1770-L1788
[mlphi]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/mediumlevelil.py#L2355-L2395
[hlphi]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/highlevelil.py#L1597-L1633
[loadssa]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/mediumlevelil.py#L2337-L2351
[storessa]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/mediumlevelil.py#L3319-L3343
[mem]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/lowlevelil.py#L4494-L4525
[bitwise]: https://github.com/Vector35/binaryninja-api/blob/775c3b5eed8598217b20e1087afe7aa092a9b4b1/python/highlevelil.py#L3786-L3814

## Fixture evidence

The tests check all four functions at LLIL, MLIL SSA and CFG HLIL SSA. They
compare the source and core on 37 encode/decode/length sequences per tier,
an aliasing case with distinct tags, uninitialized reads and out-of-bounds
loads and stores. A synthetic LLIL case makes EAX zero extension and AL slicing
observable. Two fault probes exercise strict AND and the order of a payload
read and destination check. Mutations exercise deleted loads, scratch
collisions, bad register metadata, malformed linkage, oversized shifts, SSA
widths and names, stale reads and swapped memory-phi inputs.

The MLIL `sqlite3VarintLen` regression changes only the in-memory JSON.
Swapping the counter phi inputs at block 6 puts the loop definition on the
first-entry edge from block 5. Both import paths reject it. In a second edit,
the shift phi selects the unshifted parameter on that same edge. This operand
is available, so the edit passes. For input 128 the source and imported
program both change their result from 2 to 3.

The tests also exercise `importTier` directly on both SSA tiers. A parameter
named `$load2` with value 5 plus a loaded byte 7 must return 12. Assigning an
SSA name `rsp` must leave frame-relative addresses unchanged, and an `rsp`
parameter must survive a phi. The stricter decoder rejects these noncanonical
names.

Fixture acceptance and these concrete runs are executable tests. The
preservation proofs quantify over arbitrary checked trees and finite executions.
