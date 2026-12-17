# Where is a local at this PC?

Import [Location.Defs](../../../Silmaril/Dwarf/Location/Defs.lean) for executable
operations or [Location.Thms](../../../Silmaril/Dwarf/Location/Thms.lean) for
verification. Names below are in `Silmaril.Dwarf.Location`.
For a single CU with GNU view streams, [follow each DIE from the
section bytes to a local value check](location-gnu-client.md).
For a GNU v5 local whose value changes at one PC, use
[separate GNU location views](location-gnu-views.md).
For independent range bytes, v5 headers and nonpacked starts, use
[checked range and location lookup](location-ranges.md).
For direct and indexed references that must reach a complete list boundary,
use the [packed location list reader](location-lists.md).
For typed or conditional fragments of an optimized object, use the
[piecewise evaluator](location-pieces.md).
For simple locals using branches, stack copies or signed arithmetic, use the
separate [bounded stack evaluator](location-control.md). The tree and list
readers below retain their original profile.

## Read a CU's data

The little-endian readers share [Wire](wire.md). The caller selects the object,
compilation unit, contributions, version, address size, list base address and
base-type resolver. Apply any relocations first. Pass a `Wire.Cursor` starting
at the contribution's **header** for v5, or a section slice for v4. Positions
are absolute within the section. A base address of `none` fails on relative
entries until a base selection occurs. Supply `some 0` only when justified.

1. Set `Context.version` and `size`. If the CU uses indexed addresses,
   run `readAddresses ctx ⟨.addr, addrBase⟩ cursor`. The first component
   on success is a context with a bounded lookup. The second cursor points
   past that contribution. Supply `typeAt` only for known CU-relative
   integer base-type DIEs. Their offsets and sizes are checked at use.
2. Use `decodeRanges ctx cursor ref initial` on the selected range section.
   `ListRef.direct` takes a section-tagged offset. For v5,
   `ListRef.indexed` takes the section-tagged offset of the offset array and
   a zero-based index. The address width and DWARF32/64 offset width are
   independent. Coordinates stay section-relative even for a contribution
   starting at a nonzero offset.
3. Compare the decoded ranges with independent IR ranges using `sameScope`.
   `sameScope_iff` proves equality of coverage at **every** PC by checking
   zero and the endpoints in both lists. The check is quadratic in the
   number of intervals and insensitive to order and subdivision.
4. Pass `Claim.expr bytes` or `Claim.list cursor ref` for each of
   `DW_AT_frame_base` and `DW_AT_location` to
   `decodePlan ctx initial frame localClaim`. Reuse the plan across snapshots.
   For an individual attribute, `decodeExpression` and `decodeLocations`
   return reusable IR. Use a machine with the CU's address size.

`DecodeError` preserves unsupported opcode numbers, malformed operand/stack
errors, missing external references and Wire failures. A successful empty
description records unavailability. No missing address, type, register or
byte is replaced with zero. Every expression in a selected list is decoded,
including those outside the queried PC.

### Format contracts

`addressAt_spec` identifies the exact bytes of an indexed address.
`resolve_spec` bounds the reference by the payload and identifies the direct
offset or the encoded displacement relative to the offset array.
`decodeLocations_valid` gives nonempty, representable location intervals.
`decodeRanges_valid` additionally gives pairwise disjointness.
The decoders preserve producer order. `validRanges_iff` justifies checking adjacent
spans after sorting. `decodePlan_iff` relates both attribute resolutions
and the CU width to the resulting plan. These are local contracts. There
is no proof of complete grammar conformance or of the compiler's allocation
from successful decoding.

### Byte coverage

The expression and location encodings are in §7.7 of both versions.
Version 5 specifies range codes in §7.25 and the address, range and
location table layouts in §§7.27–7.29. For section-wide partition and
format checks use [Tables](tables.md) on independently identified extents.

| Feature | Accepted profile |
| --- | --- |
| v5 `.debug_addr` | DWARF32/64, version 5, matching address size, no segment selector, exact address base, whole slots |
| v5 `.debug_rnglists`, `.debug_loclists` | Direct or indexed reference, all standard RLE tags 0–7 and LLE tags 0–8, ULEB128 expression lengths, optional default immediately before the terminator |
| v4 `.debug_ranges`, `.debug_loc` | Direct references, address pairs, all-ones base selection, zero-pair termination, two-byte expression lengths |
| Both versions | Terminator required, empty intervals ignored, reversed intervals and endpoints outside the address width rejected. Overlap is allowed for locations only. |

Location expressions accept the following `DW_OP_` operations.

| Group | Operations |
| --- | --- |
| v4 and v5 constants and sources | `addr`, `lit0..31`, `const{1,2,4,8}{u,s}`, `constu`, `consts`, `breg0..31`, `bregx`, `fbreg`, `call_frame_cfa` |
| Generic computation | `swap`, `rot`, `nop`, `plus`, `plus_uconst`, `minus`, `mul`, `and`, `or`, `xor`, `shl`, `shr`, `eq`, `ne`, `ge`, `gt`, `le`, `lt`, `deref`, `deref_size` |
| Description and composition | `reg0..31`, `regx`, `implicit_value`, `stack_value`, `piece`, `bit_piece` |
| v5 only | `addrx`, `constx`, `entry_value` with one register location, `const_type`, `regval_type`, `deref_type`, `convert`, `reinterpret` |

Each expression has at most 1024 bytes. Operation sequences lower to typed
trees. Each nonempty simple description must finish with exactly one result.
Copying and dropping subexpressions are excluded in this profile. Terminal
locations cannot be used in arithmetic. Composites require an explicit piece
operator after every component. A width check at observation time compares
the sum with the independent object width. Shift counts must be below the
word width. LEB operands use Wire's 64-bit profile.

There is no scan of unrelated lists, proof of list-start identity, CU/DIE
link checker, split or supplementary object handling, big-endian decoder,
tombstone convention or GNU extension support. Separate GNU location view
data can precede a referenced list. View coordinates and distinctions
between views at the same PC are outside the PC-only model.

### Call-frame expressions

`evalScalar width reg load initial bytes` is a separate eager stack
interpreter for [Frame](frame.md) clients under §6.4. Width is 4 or 8 **bytes**. The callbacks
return unsigned full words. Use `none` for an empty initial stack or
`some cfa` for a seeded register rule. The result is the top word.
`evalScalar_lt` proves the accepted widths and result bound.

It accepts generic constants, register-relative pushes, the generic
computation group above and `dup`, `drop`, `over`, `pick`.
Loads must be full width, with every byte address representable.
Frame-base, CFA, indexed, typed and terminal location operations are
excluded. Empty programs fail. Missing or oversized input words fail
even when the next operation would discard them. This adapter makes
no assertion about the correctness of CFI or the supplied word reads.

## What to check

1. Obtain the live local, object width in bits, bit pattern, scope and frame address
   from the compiler or source semantics. Supply a separate machine snapshot,
   including the PC, register file, byte memory and, if needed, CFA and entry registers.
2. Build an `Expected`. For allocation validation supply `layout`, an ordered list
   of places, widths and offsets. Equal values in different slots then fail.
   Without a layout only the reconstructed bit pattern is compared.
3. Use `verifyFrameLocal` for a frame description and one local. For PC-indexed
   claims construct a `Plan` with the target address size and two lists, one
   for frame bases and one for local locations. Use `Locations.single` for
   a fixed description. By `plan_check_iff`,
   `plan.check scope m base expected = .ok true` checks the target width,
   all applicable frame bases and all local copies. Both lists must cover the PC.
   `corresponds_iff` lifts this obligation to every state satisfying the client's
   live-state invariant. Proving the invariant and covering the intended states
   are separate compiler obligations.

`Locations.select` preserves all simultaneous bounded descriptions in list
order. Half-open intervals exclude their high endpoint. Only a gap permits a
default. An empty description in a bounded entry suppresses the default.
`mem_select_iff` proves membership against the declarative `Locations.Applies`.
`verifyAtPC_iff` requires an in-bounds PC in scope, at least one claim, and
agreement of **every** applicable copy. This is deliberately stronger than
finding one copy that works. To compare copies at different places, omit
`layout` or validate the copies individually with their respective layouts.

## Observations and proofs

* `Description.read` distinguishes memory, a register, an implicit or computed
  value, and an unavailable part. Empty expressions can describe optimized-out
  objects or pieces. `hole_unavailable` prevents whole-value reconstruction
  from a partial observation. Missing machine inputs are errors. A gap has
  no selected description. A recovered zero is `some 0`.
* `verify_iff` and `verifyFrameLocal_iff` characterize successful comparisons.
  A failed comparison gives `.ok false`. A frame mismatch stops before the
  local read. A missing byte, register, frame input or CFA propagates a fault
  when required. No operation infers access rights from metadata.
* `frameSlot_true` verifies a spill from independently established facts
  about the frame, offset, physical address and memory. `load_spec` relates
  every radix-256 digit of a successful read to the actual byte at that
  address. `eval_lt` bounds successful results by the indexed integer width.
* The [client](../../../Silmaril/Dwarf/Location/Tests.lean) checks a spill,
  overlapping copies, a wrong layout and frame, a missing byte, a partial
  object and signed conversion using kernel reduction.

## Profile and specification

[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.5–2.6, 2.17 and 3.3
cover expressions, location descriptions, address ranges and subprograms.
The [version 5 errata inventory](errata.md) pins the artifacts and lists
open features. The relevant corrections have the following coverage.

* Issue 181205.1 (§2.6.1.2) is reflected in empty pieces and
  `hole_unavailable`. Issue 211022.1 (§2.17) is reflected in discarding
  equal resolved endpoints, including zero-length entries.
* Issue 230808.1 (§2.5.1.7) is modeled only for a register location.
  `entryReg` observes the register on function entry, independently of
  `reg` at the current PC. Nested entry computations are unsupported.
* Issue 230120.1 on inter-module references and the split-unit corrections
  are outside this profile. Scope is an external input. The §3.9 corrections
  concerning derivation of scope from DIE attributes remain open here.

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) §§2.5–2.6 and 2.17
share generic integer expressions, simple/composite descriptions and
PC ranges. Explicit base types and entry values are version 5 features.
The semantic checkers operate on **resolved IR**. Reader successes carry
the local contracts above. Complete conformance, including all errata,
remains open.

The target is flat, little-endian, with low-order subregister pieces and
LSB-first bit offsets. It uses 1, 2, 4 or 8 address bytes. The client maps
DWARF register numbers to address-sized low bits. Unwinder and function-entry
inputs need their own justification. Frame expressions produce the base
directly. Register frame descriptions use the register contents. Recursive
frame dependencies fail. Expression arithmetic wraps at the address width.
Reads crossing its boundary fail. Objects contain 1–4096 bits.

`Expr ty` distinguishes the generic word from CU-relative signed and unsigned
integer types of 1, 2, 4 or 8 bytes. Binary operations take generic words.
Ordering comparisons use signed operands.
Conversion uses the source signedness and destination width. Reinterpretation
requires equal widths. Register locations are separate from stack values.
No floating-point, segmented or alternate address spaces, vendor extensions,
branches, calls, TLS, implicit pointers or general entry-state evaluator are
modeled. Scope, relocation, register conventions, type resolution and source
identity remain client inputs. These assumptions exclude a whole-program
compiler correctness claim.

The [Wasm adapter](../../../Silmaril/Wasm/Tools/Dwarf/Location/Thms.lean)
converts resolved addr2line ranges in both directions and preserves half-open
membership. It leaves the Wasm reader and its filtering policy unchanged.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.Tests +Silmaril.Dwarf.Location.SectionTests \
  +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Location.SectionTests
lake env leanchecker --fresh Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env lean -DwarningAsError=true Silmaril/Dwarf/Location/Tests.lean
node tests/ssa/krishnaswami/check_docs.cjs
```

[SectionTests](../../../Silmaril/Dwarf/Location/SectionTests.lean) includes
kernel-checked expression examples and executable checks for the list tags,
boundaries, malformed inputs, typed operations and a seeded CFA expression.
The larger byte fixtures are regression tests.

For a live Linux x86-64 test, install GCC, Clang, GNU binutils, Python 3
and GDB with permission to debug its own child. Then run

```sh
lake env python3 tests/dwarf/location_compilers.py
```

The [driver](../../../tests/dwarf/location_compilers.py) builds one small
non-PIE C executable with each compiler at `-O2`, in both versions.
It reads the CU references and a location row with `readelf`. The
[Lean client](../../../tests/dwarf/LocationCompiler.lean) compares coverage
with the independent function extents from `nm`. The driver strips debug
information from a copy, stops it at the row's first PC and reads all 16
general-purpose registers in [x86-64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI)
DWARF order. The client checks the claimed register, the source result of
`33 + 9` and rejection of a wrong value. This tests one live observation
per executable. It assumes this fixture produces a zero CU base, two
function symbols and a register location. Output can vary by toolchain.
