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
describes a tree language and the analyses between levels. The linked Python
API documents operand shapes and operations. The following choices specify the
profile of the archived 6.0.10905 export where those descriptions or the JSON
leave information out.

* **LLIL.** [RegisterInfo](https://api.binary.ninja/_modules/binaryninja/architecture.html#RegisterInfo)
  includes a separate extension policy. The JSON has only parent, offset and
  size. The decoder checks an explicit x86-64 low-slice table and accepts
  only 32-bit zero-extending and full 64-bit writes, with no RSP writes.
  [SET_REG](https://api.binary.ninja/_modules/binaryninja/lowlevelil.html#LowLevelILFunction.set_reg)
  can carry implicit flag writes. We assume the export makes all relevant
  conditions explicit via comparisons and the one-bit `cond:0` flag.
  LLIL jump targets are instruction indices. Falling through a leader is a jump.
* **ABI.** Function order and arity come from [the adapter](../Import.lean).
  Supply raw 64-bit arguments in RDI, RSI order (RDI alone for length), or
  SSA parameter order, then the incoming frame address. Reads mask to their
  stated width. Direct tail transfers preserve the frame argument, memory and
  trace, with fresh locals. [RET](https://api.binary.ninja/_modules/binaryninja/lowlevelil.html#LowLevelILFunction.ret)
  jumps to an address, and [POP](https://api.binary.ninja/_modules/binaryninja/lowlevelil.html#LowLevelILFunction.pop)
  ordinarily reads and adjusts the stack. We require exactly `RET(POP.q)`
  and assume valid external linkage. The observation excludes that read,
  stack adjustment and control destination, and returns low EAX. SSA returns
  one 32- or 64-bit expression at its exported width.
* **SSA.** [MLIL](https://api.binary.ninja/_modules/binaryninja/mediumlevelil.html#MediumLevelILVarPhi)
  and [HLIL](https://api.binary.ninja/_modules/binaryninja/highlevelil.html#HighLevelILVarPhi)
  expose phi source lists. We trust the exporter's mapping to predecessor keys,
  SSA dominance and the conversion of structured HLIL to explicit CFG edges.
  Checks cover canonical keys, edge coverage, unique definitions, and widths
  traced back from reads through phis to assignments and parameters. Only the
  low byte is supported for a field. Some unused MLIL phis mix widths or have
  unbound version-zero inputs. No width is inferred for a dead destination.
* **Memory.** [LOAD_SSA](https://api.binary.ninja/_modules/binaryninja/mediumlevelil.html#MediumLevelILLoadSsa),
  [STORE_SSA](https://api.binary.ninja/_modules/binaryninja/mediumlevelil.html#MediumLevelILStoreSsa)
  and [memory phis](https://api.binary.ninja/_modules/binaryninja/highlevelil.html#HighLevelILMemPhi)
  carry version operands. `validateSSA` checks unique publications, current
  versions at reads and writes, incoming memory-phi edges, joins, reachable
  coverage and tail inputs. The semantics takes one current byte image after
  this check. It assumes the annotations describe that image, with stack aliases
  and address-of offsets relative to incoming RSP. It does not prove a persistent
  version-store model or the exporter's alias analysis.
* **Effects.** [Loads and stores](https://api.binary.ninja/_modules/binaryninja/lowlevelil.html#LowLevelILFunction.load)
  use little-endian byte counts. A whole access must fit one region, and loads
  require initialized bytes. The source evaluates left to right, including a
  store's pure address before its value and the write check after it. At most
  one load may occur in an assignment or store payload. Nested memory addresses,
  effectful exits, ordinary calls and non-immediate or out-of-range shifts are
  excluded. Operand nesting is limited to 64 levels.

## Fixture evidence

The tests check all four functions at LLIL, MLIL SSA and CFG HLIL SSA. They
compare the source and core on 37 encode/decode/length sequences per tier,
an aliasing case with distinct tags, uninitialized reads and out-of-bounds
loads and stores. A synthetic LLIL case makes EAX zero extension and AL slicing
observable. Mutations exercise deleted loads, scratch collisions, bad register
metadata, malformed linkage, oversized shifts, SSA widths and names, stale
reads and swapped memory-phi inputs.

The tests also exercise `importTier` directly on both SSA tiers. A parameter
named `$load2` with value 5 plus a loaded byte 7 must return 12. Assigning an
SSA name `rsp` must leave frame-relative addresses unchanged, and an `rsp`
parameter must survive a phi. The stricter decoder rejects these noncanonical
names. Fixture acceptance and these concrete runs
are executable tests. The preservation proofs quantify over arbitrary checked
trees and finite executions.
