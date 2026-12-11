# Relational x86 ABI contracts

An ABI describes how to interpret two states of a call and where to look
for each field. [Contract.Defs](../../../Silmaril/X86/ABI/Contract/Defs.lean)
and [Contract.Thms](../../../Silmaril/X86/ABI/Contract/Thms.lean) use only
Lean's core library. All names below are in `Silmaril.X86.ABI`.

## Model a call

Instantiate `Contract Index Before After width`. Choose a signature or call
number as the index and a bit width for each named register cell. Each index
has its own `Arguments`, `ReturnValue`, `Context` and `Field` types. A
context can record an entry stack pointer, an output buffer address or
private state. Use `Unit` where a component is unnecessary.

* `Holds i b k x a y` checks `pre i b k x` and `post i b k x a y`.
  The initial state, context and arguments are shared even if the
  corresponding registers are overwritten.
* `Relates` hides the context. `Step` also hides the arguments and result.
  `Dispatch` selects the index from the initial state. A selector returning
  `none` has no modeled step. To model an unknown number that returns an
  error, include such a case in the client's index.
* `comap` reads the state via two functions. `via` uses two representation
  relations, allowing partial or ambiguous representations. Its entry
  witness is carried in the context. `via_relates` characterizes the
  resulting relation, and `via_graph` recovers `comap` for functions.
  Neither operation implies that omitted state is preserved.

## Query a field

Use `inputs i k x q` at entry, `outputs i k x y q` at return, or
`locations i k x y phase q` once both sides are available. The query has
a client-defined field, a direction from the callee's perspective, and a
role. Phase and direction are independent. For example, a client can
describe the capacity of an output buffer before the call and the shorter
interval actually returned afterward.

| Example field | Role | Physical location |
| --- | --- | --- |
| Scalar argument | `value` | Register bits or stack bytes |
| Pointer argument | `address` | Register bits or stack bytes holding the address |
| Contents of the pointed-to buffer | `pointee` | Addressed bytes, possibly unknown |

Use a field type that names subfields when a value occupies several places.
The role is a query key. The client defines the answer and proves that it
corresponds to its layout and state predicates. A pointer in a stack slot
does not by itself imply any access to the pointee.

A `Footprint` has independent `registers` and `memory` answers. Each
`Ranges` contains a list of known locations and a completeness bit.
Completeness applies to this logical field, role, direction and phase.
Even an exact answer places no execution-level bound on accesses or
changes to unlisted locations.

| Answer | Meaning |
| --- | --- |
| `.empty` | No locations |
| `.exact xs` | All locations are listed |
| `.unknown` | No locations resolved |
| `⟨xs, false⟩` | These locations are known, others may exist |

`append` combines lists and preserves completeness only when both lists
are complete. `overlapsReg` and `overlapsMem` return `some true` for a hit,
`some false` for an exhaustive miss, and `none` for an unresolved miss.
`Refines` retains every known entry and preserves exhaustive answers up to
membership. It ignores order and duplicates. It does not identify two
different partitions of the same covered region. `Ranges.Refines.test`
proves that any definite answer survives refinement.

`RegRange.mk? width r lsb count` measures bits from the least significant
bit. Use the **same storage cell** for aliases such as AL, AH and EAX.
`ByteRange.mk? address length` measures bytes in the 64-bit address space.
Both use natural-number arithmetic on half-open intervals. The base must
be below the limit even for size zero, and the exclusive end may equal
the limit. Check address arithmetic *before* narrowing to a machine word.
`Ranges.ofOption` keeps a failed range computation unresolved. A client
can also reject the call in its precondition.

## Add memory and project back

`Enrichment` adds separately indexed input and output payloads, predicates
and memory queries. `enrich` retains the original register queries and
conjoins the predicates. `forget` removes the payloads and targets the
base with memory queries hidden (`registerQueries`). `forgetTo` targets
the original base when the new memory queries refine its answers, for
example when the base already knows the stack locations. Neither
construction requires that every register call admit a memory witness.

`Projection` also relates independently defined contracts. It maps states
and payloads forward and shared field names backward. Its laws cover
entry, successful return and both sets of queries. `comp` composes these
maps. `holds`, `relates`, `step`, `dispatch` and `locations` transport
calls and query information. Dispatch requires agreement of the selectors.

## Machine interpretation and evidence

[Machine.Defs](../../../Silmaril/X86/ABI/Contract/Machine/Defs.lean) and
[Machine.Thms](../../../Silmaril/X86/ABI/Contract/Machine/Thms.lean)
connect the interface to existing models.

| Claim | Lean evidence |
| --- | --- |
| Overlap means a shared bit or byte, including empty and adjacent span cases | `Span.overlaps_iff`, `Span.disjoint_iff`, `RegRange.overlaps_iff`, `Footprint.overlapsMem_true`, `Footprint.overlapsReg_true` |
| Extraction returns the named bits of an x86 register | `RegRange.extract_bit`, `RegRange.read_gpr` |
| The bounded span agrees with [x86 modular ranges](../../../Silmaril/X86/Spec/Ensures.lean) and [process permissions](../../../Silmaril/Process/Memory.lean) | `ByteRange.toSpec_covers`, `ByteRange.separate_iff`, `ByteRange.ofSpec?_isSome`, `ByteRange.permitted_iff` |
| An optional decoded value agrees with the observed bytes given a sound decoder | `MemoryValue.load?_sound`, `MemoryValue.output?_sound`, `Read.represents`, `Written.represents` |
| A concrete store yields a typed observation and preserves bytes outside the span | `MemoryValue.written_of_writeBytes` |
| With a frame, a definite miss preserves the entire read result | `Footprint.readBytes_eq` |
| A projection using one state map simulates a [relational fragment](../../../Silmaril/Machine/RegisterFragment/Sim/Defs.lean) | `Contract.Projection.sim` |
| Substitution into a [function specification](../../../Silmaril/X86/FnContract/Defs.lean) also requires entry coverage and write-bound refinement | `Contract.Projection.sub` |

`onMachine` projects `MState` to `State` before adding memory predicates.
`MemoryValue.load?` returns `none` if the input read fails and
`some ⟨range, none⟩` if bytes are available but the decoder fails.
`output?` checks entry write permission and observes the final backing
bytes, even on write-only mappings. This observation alone cannot prove
that a write occurred. The representation relation determines byte order.

`toSpec` requires a separate bound on **all** writes, including temporary
ones. An incomplete bound excludes no address. A list of value locations
alone does not establish a frame, instruction trace, termination, access
permissions or architectural write effects such as zeroing upper bits.
The interface imposes no syscall catalogue, type classification, variadic
layout or pointee policy.

## Read a typed register selection

The [register layer](x86-registers.md) and
[generic codecs](../../../Silmaril/Machine/ArchFragment/Codec.lean) are
from revision `e10fd6c75fba9bff8e465c333ccd5de78a97fc94`.
Import `Silmaril.X86.ABI` for the bridge and both clients.
[Bridge.Defs](../../../Silmaril/X86/ABI/Bridge/Defs.lean) and
[Bridge.Thms](../../../Silmaril/X86/ABI/Bridge/Thms.lean) expose the shared
operations.

1. Given a query footprint `fp`, choose `Bank.gprs` for Linux or
   `SysV.Bridge.bank` for System V. Each bank assigns an available
   architectural name of the right width to each cell admitting a range.
2. `bank.selection fp` is the set of whole cells carrying the known
   register slices. `Registers.selected (bank.subset fp) state` reads
   that subset. Several slices can share one cell. Keep `fp` for the
   bit bounds, slice order and completeness flag.
3. `(bank.observe fp state).get slice listed` returns exactly
   `BitVec slice.bits.size`, given a proof of membership in
   `fp.registers.known`. `slice_bit` relates each bit to its position in
   the cell. `slice_restrict` and `selection_subset` justify using a
   larger selection or refining a query.

`Bank.Samples` has a total parser from selected cells. It does not
constrain bits outside the listed slices. `Contract.viaCodec` transports
the two states using only their `SimplyRepresented` relations. The
`viaCodec_partialParse`, `viaCodec_partialRepr` and `viaCodec_totalParse`
laws characterize the same relation when the indicated capabilities
exist. As with `via`, the entry witness is shared with the return.

### Linux packets and signature values

[Linux.Bridge](../../../Silmaril/X86/ABI/Bridge/Linux/Thms.lean) derives a
bijection between `RawEntry` and the selected RAX and six full GPRs for
the entry family. `unpack_pack` and `pack_unpack` prove both directions.
The singleton return selection uses `Bijection.on` and `tupleEquiv` for
the full RAX word. `selections_iff` proves that the transported packet
contract agrees with the state-based register contract. `full_selections`
projects a valid memory observation to this same boundary.

The signature-specific `Arguments` and `ReturnValue` instances instead
supply partial parsers. A mismatched selector or impossible ordinary
return fails. `selector_eax`, `args_iff`, `operand_get` and `result_iff`
connect these views to the state and the logical operand widths.
A narrow operand, unused slot or i386 return can discard bits.
Encoding the typed value gives a representative. Only the full raw
packet and full return word have the lossless round trips above.

### System V carriers and values

[SysV.Bridge](../../../Silmaril/X86/ABI/Bridge/SysV/Thms.lean) observes
the FFI state's full GPRs, RIP, ZMM cells and logical ST entries.
`pool_features` also permits selection from an extended x86 state.
The ST index is relative to TOP in that state's x87 stack.
`Storage t rs` takes the selected cells and a separate reader for
addressed memory. `read_slice` proves agreement with the native
little-endian register reader, including nonzero vector offsets.
When all register slices convert, `related_iff` recovers the native
masked input representation using `storage`. For returns,
`output_related_iff` uses `outputStorage` and the native output observer.
An indirect result can occupy a write-only mapping. Its observation
checks final write permission and backing without requiring read
permission. This yields
`named_related`, `extra_related` and `result_related` at the call
boundary. The relation respects padding and does not choose a union tag.

A pointer's carrier can be a register or a stack slot. Its ordinary
pointee has no ABI-specified extent. Hidden result storage has separate
rules. `al_location`, `al_read` and `al_entry` connect variadic AL to
the low byte of RAX and the plan's vector-count bound. `saved_view`
derives equality of the callee-saved selection from the postcondition.
Absence from a query gives no such guarantee.

The [bridge regressions](../../../Silmaril/X86/ABI/Bridge/Examples.lean)
prove a noncanonical Linux read packet satisfies the selected call
relation and exercise selector rejection and i386 return truncation.
They also read a 16-byte System V vector, compare its two eightbyte
slices with the native argument reader, and identify the upper slice
with bits 64–127 of the architecture fragment's physical ZMM0 cell.
The write-only result regression recovers three longs through
`outputStorage` while the input reader fails on the same range.

## Reproduce

The machine interfaces used here are from Silmaril revision
`40c604d375aaf894ed0e4dbab896a55dd696dd4f`. Use the repository's
[toolchain](../../../lean-toolchain) and [dependency pins](../../../lake-manifest.json).

```sh
lake build --wfail +Silmaril.X86.Registers.Tests +Silmaril.X86.ABI.Bridge.Examples
lake build --wfail Silmaril.X86.ABI.Contract.Thms Silmaril.X86.ABI.Contract.Machine.Thms Silmaril.X86.ABI.Contract.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/X86/ABI/Contract/Examples.lean
scripts/check-layout.sh
```

The [regressions](../../../Silmaril/X86/ABI/Contract/Examples.lean) include
a synthetic short store with an overwritten address register, the projection
to register states, an ambiguous representation, alias and overflow cases,
and executable checks on write-only, unbacked and undecodable memory.

## Public conventions motivating the interface

* [System V AMD64 psABI, Parameter Passing and Returning of Values](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex#L543)
  distinguishes register, stack and indirect locations.
* [Linux v6.12 x86 syscall accessors](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/arch/x86/include/asm/syscall.h)
  separate the saved number, arguments and return value.

These references motivate the independent index, context and query fields.
Conformance to either convention requires a concrete client.
