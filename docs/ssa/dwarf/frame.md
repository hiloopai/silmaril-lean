# DWARF call frame information

Use [Frame.Defs](../../../Silmaril/Dwarf/Frame/Defs.lean) for executable code and
[Frame.Thms](../../../Silmaril/Dwarf/Frame/Thms.lean) for proofs. The namespace is
`Silmaril.Dwarf.Frame`. This model is object-format independent. The Wasm
addr2line API handles source and inline call sites separately.

For Linux x86-64, see the separate [ELF exception-frame profile](frame-elf.md).
It covers PC-relative `.eh_frame` records and a compiler client that steps
from a direct call through a leaf's return. The shared `DebugFrame.checkRange`
also works on a decoded `.debug_frame` with independent interval observations.

## Check a compiler's unwind rules

1. Lower a compiler's resolved CIE and FDE to [Cie and Fde](../../../Silmaril/Dwarf/Frame/Program/Defs.lean).
   Use byte displacements in edits and **unscaled** deltas in `Instr.advance`.
   `Fde.compile` builds a table once and checks the whole program.
2. For each instruction of interest, supply its exact PC and a
   [Machine](../../../Silmaril/Dwarf/Frame/Recovery/Defs.lean) from the current
   execution. Supply the expected CFA, return address and any required caller
   registers independently, for example from a call-entry log.
3. Run `validateAt table pc machine snapshot`. Only `.ok ()` confirms the
   requested projection. To check already selected rules directly, use
   `validate rules returnReg machine snapshot`.
4. To check several points at once, give `validateSamples` a list of
   `Sample` records. A failure identifies the first failing PC and its cause.

An empty register list still checks the CFA and return column. Conflicting
requests for one column cannot both pass. A mismatch reports the expected and
actual values. Missing registers, absent memory, undefined columns, unsupported
expressions, wrong width, uncovered PCs and ambiguous coverage are distinct
errors. An undefined return column can indicate the end of a stack (§6.4.4).
It cannot certify a transition to another caller.

[The runnable client](../../../Silmaril/Dwarf/Frame/Tests.lean) checks a synthetic
prologue, epilogue and saved body state. The body recovers a saved frame pointer
from memory even though the current frame pointer differs. Changing just the
expected return address makes the comparison fail without changing the program.

## Check a recorded call

Use [CallSite and validateCall](../../../Silmaril/Dwarf/Frame/Call/Defs.lean)
when a call is expected to resume immediately after its instruction.
Supply its address, positive byte length, target entry and the ABI's return
column independently. Also supply the expected CFA and any preserved
caller registers. The checker computes the expected return address as
`address + size`, rejecting overflow. It requires the unique covering
FDE to start at the recorded target and its CIE to name the expected
return column. It compares the recovered values with the caller evidence.

```lean
import Silmaril.Dwarf.Frame.Defs
open Silmaril.Dwarf.Frame

def checkRecordedCall (bytes : ByteArray) (site : CallSite) (pc : Nat) (m : Machine) :
    Except DecodeError (Except CallError Unit) :=
  validateCall .little bytes site pc m
```

The outer result reports section errors. The inner result distinguishes
invalid extents, target and column mismatches, and unwind failures. For
multiple observations, decode once and use `sectionData.checkCall` with
`scalarEvaluator endian` to enable supported expressions.

[The call theorems](../../../Silmaril/Dwarf/Frame/Call/Thms.lean)
characterize success by `DebugFrame.CorrectCall`. `validateCall_witness`
connects the independent encodings of the linked records directly to
`Fde.CorrectAt` for the expected caller. The [kernel-checked client](../../../Silmaril/Dwarf/Frame/Call/Tests.lean)
also exercises ambiguity, overflow and a different call length.

This optional profile assumes the supplied extent and target describe an
executed call. It does not derive the call instruction from the return
address, prove execution, or cover tail calls, delay slots, adjusted return
addresses, split functions whose selected FDE starts elsewhere, or end of
unwinding. See §6.4.4 of both editions. For other calling conventions,
use `validateFrame` with an explicit return address.

## Read a standard frame section

[Decoder.Defs](../../../Silmaril/Dwarf/Frame/Decoder/Defs.lean) consumes a
relocated, uncompressed `.debug_frame` section. The following client checks a single observation.

```lean
import Silmaril.Dwarf.Frame.Defs
open Silmaril.Dwarf.Frame

def checkFrame (bytes : ByteArray) (sample : Sample) :
    Except DecodeError (Except CheckError Unit) :=
  (decodeFrame .little bytes).map fun sectionData =>
    sectionData.validateAt sample.pc sample.machine sample.caller
```

The outer result checks the supported frame structure and program. The inner
result checks the caller. For a batch, decode once and call
`validateSamples sectionData.table samples`. For diagnostics, inspect
`sectionData.descriptions` for each FDE's offset, linked CIE offset, decoded
program and table. Offsets are relative to the **start of the supplied section**.
Pass the original section bytes starting at offset zero.

| Feature | Accepted profile |
| --- | --- |
| §§6.4.1, 7.2, 7.4 | Both byte orders. DWARF32 or DWARF64 initial length and identifier per record. Each record starts and ends at a multiple of its target address size. |
| CIE (§6.4.1) | All-ones identifier, version 4, empty augmentation, address size 4 or 8, no segment selector, code/data factors and unsigned return column. Checks even unused CIE initial programs. |
| FDE (§6.4.1) | Absolute CIE section offset, flat initial address and byte range. Two passes permit forward references and reject pointers to FDEs, interior bytes or missing entries. |
| Instructions (§6.4.2, DWARF 5 Table 7.29 / DWARF 4 Figure 40) | Three primary classes and extended opcodes 0x00–0x16. ULEB/SLEB operands use [Wire](wire.md). Data offsets are scaled only where specified, including signed forms. All expression blocks must pass static checks. |

The empty section decodes to an empty catalog. No PC then has coverage.
An unsupported opcode or truncated operand in any entry fails the entire
decode. Nonempty augmentation strings and user-defined opcodes are rejected.

### Independent header and instruction encodings

The [Encoding specification](../../../Silmaril/Dwarf/Frame/Encoding/Defs.lean)
is separate from the executable CIE reader, opcode table and operand
patterns. It uses Wire's byte relations and the normalized Frame IR.
[Encoding.Thms](../../../Silmaril/Dwarf/Frame/Encoding/Thms.lean) exports
the following contracts.

| Contract | What it checks |
| --- | --- |
| `header_iff` | Version byte, zero augmentation byte, embedded or external target width, zero segment size where present, alignment, ULEB code factor, SLEB data factor and version-specific return column. The resulting cursor marks the start of the initial program. |
| `Form.table`, `table_exhaustive` | Every independently numbered form has exactly the specified operand and result relation. Every recognized code belongs to a named form. Primary arguments are bounded by 64, and the 23 extended forms cover codes 0x00–0x16. |
| `rawInstruction_iff`, `instruction_iff`, `program_iff` | Numeric fields, order, signedness, data scaling, exact block lengths and resulting instructions. The latter two also require static expression admission. |
| `common_iff`, `fields_iff` | The full CIE body with successful initial-rule evaluation, or the FDE body using its resolved CIE. A syntactically valid header can still have an unusable initial program. |
| `origins` | Each returned CIE has a source witness. Each returned FDE has an `Encoding.PairAt` witness for itself and its linked CIE in the same scan. |

The independent form numbers and field relations are the formal reading of
DWARF 5 §§6.4 and 7.24 and DWARF 4 §§6.4 and 7.23. Review them against
the editions cited below. The proofs do not independently verify the
`DW_OP` table or the meaning of a machine instruction.

### Instruction grammar and static expression checks

[Grammar.opcode](../../../Silmaril/Dwarf/Frame/Grammar/Defs.lean)
is the auditable table of productions and normalized results.
`Pattern.Matches` describes the operands by Wire's radix digits, signed
or unsigned LEB digits and exact byte slices. `Decode.rawInstruction_iff`
characterizes decoding one instruction by this relation, with the original
cursor and the first unused byte. The independent Encoding theorems above
add verification of the table itself.

`Decode.instruction_iff` adds `Expression.Allowed`.
`Decode.program_iff` extends the equivalence to the entire bounded stream,
including padding. `Decode.common_iff` checks the initial edits after the
versioned CIE header and successful initialization. `Decode.fields_iff`
covers the two address-sized FDE fields and the program at the CIE's
data alignment factor. `decodeFrame_programOrigins` supplies a witness
in the scanned section for each returned CIE and FDE. From each witness,
`Decode.ProgramBytes.allowed` applies to every instruction.

The [static check](../../../Silmaril/Dwarf/Frame/Expression/Defs.lean) runs
before `decodeFrame` returns, even for overwritten rules, unused CIEs and
unrequested columns. An error gives the CFI opcode's section offset and a
cause. Operator and operand positions in the cause are block-relative.
This deliberately narrows the earlier reader's acceptance of opaque blocks.

* DWARF 4 §6.4.2 excludes `DW_OP_call2`, `DW_OP_call4`, `DW_OP_call_ref`,
  `DW_OP_push_object_address` and `DW_OP_call_frame_cfa`.
* DWARF 5 §6.4.2 additionally excludes `DW_OP_addrx`, `DW_OP_constx`,
  `DW_OP_const_type`, `DW_OP_deref_type`, `DW_OP_regval_type`,
  `DW_OP_convert` and `DW_OP_reinterpret`. Both header modes enforce
  the combined set. These operators report `forbiddenOp`.
* Supported scalar encodings include addresses, fixed and LEB constants,
  literals, base-register offsets, stack operations, full-word dereferences,
  selected arithmetic, logical and comparison operators and NOP.
  `Expression.operator` lists exact opcodes, operand widths and stack
  effects. Other operators, including nested blocks and branches, fail
  with `unsupportedOp`. A byte inside a constant or LEB operand is never
  interpreted as an operator.
* `Expression.check_iff` characterizes admission by a nonempty block
  of at most 1,024 bytes and a derivation of `Expression.Safe`.
  Every operator must meet its stack requirement and a result must remain.
  This check works in both byte orders. It reads no machine state and
  does not establish successful evaluation or agreement with the caller.

For a compiler that constructs IR directly, `Expression.operand` gives
the seed height and block to pass to `Expression.check`. Only the checked
byte reader enforces this profile automatically. `Decode.rawInstruction`
is a low-level syntax API and gives no expression admission guarantee.

### Scalar expressions

Use `validateFrame .little bytes sample` for a section containing scalar
expressions. It uses the same byte order for section decoding and expression
evaluation. The optional final argument is the legacy target width. To reuse
a decoded section across observations, pass `scalarEvaluator endian` to
`sectionData.validateAt` or `validateSamples` with the same byte order as
the section. Lower-level validators still default to rejection on use.

| Instruction | Initial stack | How Frame uses the top result |
| --- | --- | --- |
| `DW_CFA_def_cfa_expression` | Empty | CFA |
| `DW_CFA_expression` | CFA | Load a full word at the result address |
| `DW_CFA_val_expression` | CFA | Caller column value |

The [adapter](../../../Silmaril/Dwarf/Frame/Scalar/Defs.lean) uses
[Location's scalar profile](location.md) for little-endian 4- or 8-byte
words. Register reads and dereferences are eager. Generic expression
arithmetic follows Location's target-width semantics, including modular
operations. Non-expression Frame displacements still reject overflow.
Frame reports missing register and word evidence separately from expression
failures. Big-endian blocks, circular `DW_OP_call_frame_cfa`, object and
CU references, frame-base expressions, pieces and branches are outside
this profile. A block on an unrequested column is not evaluated.

The [adapter theorems](../../../Silmaril/Dwarf/Frame/Scalar/Thms.lean)
relate all three rules to `Location.evalScalar`, including the additional
word load for `DW_CFA_expression`. `validateFrame_iff` characterizes success by
successful decoding and `DebugFrame.CorrectAt` for the supplied sample. Its
expression semantics are relative to Location, without any claim of a
complete `DW_OP` grammar. The [synthetic client](../../../Silmaril/Dwarf/Frame/Scalar/Tests.lean)
checks all three rules against the same snapshot and exercises missing
evidence and prohibited operators.

### Optional legacy CIE headers

Compilers can emit legacy CIEs even when their compilation units use DWARF 4
or 5. By default, version 4 is required. If the target width is independently
known, `decodeFrame .little bytes (some .w64)` also accepts the header layouts
of [DWARF 2](https://dwarfstd.org/doc/dwarf-2.0.0.pdf) and
[DWARF 3](https://dwarfstd.org/doc/Dwarf3.pdf) §§6.4.1 and 7.23.
CIE version 1 uses a one-byte return column and version 3 uses ULEB.
Neither includes the address and segment sizes. Only these legacy entries use
the supplied width. Version 4 always reads its own size fields.

This compatibility option retains modern record framing, alignment and
instruction semantics. It neither infers a version from a compilation unit
nor checks conformance to either older standard.

### Guarantees for both modes

`decodeFrame_linked` proves that each returned FDE links to exactly one
returned CIE at its stated offset and that recompiling its program yields
the stored table. `DebugFrame.Linked.partitions` gives coverage of each
FDE. `DebugFrame.validateAt_iff` characterizes a successful check by
`DebugFrame.CorrectAt` on the unique covering FDE's **original program**.
`Decode.entry_iff` characterizes the identifier field and the bounded split
after reading the length. `Decode.entry_fields_iff` gives the same contract
using Wire's independent byte relation for the length and its format marker.
`decodeFrame_spans` accounts for the whole section. From the resulting
`Decode.Spans`, use `ordered` to show that the entry starts strictly increase,
their spans do not overlap and their bodies stay within the supplied bytes.

`decodeFrame_inventory` identifies the complete ordered lists of CIE offsets
and FDE offset/pointer pairs from that split. `decodeFrame_source_links`
gives both entry witnesses for every returned FDE. This excludes a pointer
into the interior of an entry, even if those bytes look like a valid CIE.
The byte and linkage theorems do not establish full DWARF expression
semantics, caller-state truth or ABI conformance.

[Decoder tests](../../../Silmaril/Dwarf/Frame/Decoder/Tests.lean) use synthetic
byte lists and executable guards. The guards supply no proof terms. They cover
both length formats, forward links, all standard CFI opcodes, malformed
links and truncation at a contribution boundary.
[Expression tests](../../../Silmaril/Dwarf/Frame/Expression/Tests.lean)
place each prohibited byte both in an operand and at an operator boundary.

## What the IR theorems establish

* `Fde.compile_partitions` gives adjacent nonempty intervals carrying the CIE's
  width and return column. `Fde.compile_lookup` relates unique in-range lookup
  to §6.4.3 prefix interpretation using the same individual instruction steps.
  `Partitions.lookup_outside` excludes PCs outside the half-open FDE range.
* `CfaRule.recover_iff` and `Rule.recover_iff` characterize recovery by
  equations on the supplied registers, signed addresses, memory and evaluator.
  An offset rule loads a word. A value-offset rule returns the address itself.
* `validate_iff` characterizes agreement with the independent snapshot.
  `validateAt_iff` adds a unique covering row and matching machine width.
  `validateSamples_iff` requires a nonempty list and agreement at every sample.
* For a single compiled FDE, `Fde.validateAt_iff` characterizes success by
  `Fde.CorrectAt` on the original program and the two observations, without
  mentioning the table. The client proves `body_correct` this way. Successful
  compilation alone establishes no agreement with execution.

## Profile and limits

The common rules come from [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf)
§§6.4.1–6.4.4 and §7.24 and [DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf)
§§6.4.1–6.4.4 and §7.23. Both specify CIE version 4. See the
[DWARF 5 errata](https://dwarfstd.org/errata-dwarf5.html) and
[issue 230103.1](https://dwarfstd.org/issues/230103.1.html) for the §6.4.2.4
clarification. Remember and restore state include the CFA and all register rules.
They never rewind the PC. Restoring one column uses the final CIE initial rule.

* In the decoded IR, CIE initialization starts with undefined rules and
  accepts edits and padding. The FDE supports location moves, edits, column
  restore and a state stack. CFA register-only and offset-only edits require a
  register-based CFA. A zero advance is inert. Other moves must strictly
  increase the PC without passing the exclusive end. A move to that end emits
  no empty trailing row. A zero code factor, empty range, address overflow and
  stack underflow fail. Unpopped states have no effect at end of stream.
* This scalar profile uses flat 4- or 8-byte words, checked direct displacements without
  wraparound and partial loads of one whole word. The client determines register
  numbering and byte order. Recovery reads the same immutable machine for all
  columns. No ABI defaults, architectural rules, subword or vector registers,
  return-PC adjustment, execution trace or completeness of sampling is inferred.
* Expression rules carry byte blocks. The default evaluator rejects them on
  use. An optional `Evaluator` receives an empty stack for the CFA and the CFA
  as initial scalar for either register expression. The proof is relative to
  that evaluator. Use the static check above for IR supplied directly.
* The checks do not establish consistency with a compilation unit’s address
  size, relocations or binary layout.
  Use the [ELF reader](frame-elf.md) for the supported `.eh_frame` encoding.
  Personality functions, signal frames and language-specific unwind data
  remain unsupported.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Frame.Tests +Silmaril.Dwarf.Frame.Decoder.Tests \
  +Silmaril.Dwarf.Frame.Scalar.Tests +Silmaril.Dwarf.Frame.Expression.Tests +Silmaril.Dwarf.Frame.Call.Tests \
  +Silmaril.Dwarf.Frame.Eh.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Decoder.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Scalar.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Expression.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Call.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Eh.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/dwarf/FrameAxioms.lean
```

### Independent compiler test

On Linux x86-64 SysV with GCC, Clang, GNU objcopy and the system C
headers, run the [compiler harness](../../../tests/dwarf/frame_compilers.sh)
after the build above.

```sh
lake env bash tests/dwarf/frame_compilers.sh
```

The harness builds and runs its own toy input in a temporary directory.
Set `GCC` or `CLANG` to override the system compiler paths. DWARF 4 and 5
at `-O0` and `-O2` exercise compiler-generated, linked `.debug_frame`
with frame pointers and legacy header compatibility enabled. The caller
records its stack pointer, frame pointer, callee entry, call label and
return label before the call. The difference between the two labels
must match the five-byte direct `CALL rel32` used by this fixture.
The callee records a PC, current registers and two saved stack words
without consulting any debug data. The [Lean client](../../../tests/dwarf/FrameCompiler.lean)
compares the recorded call and recovered caller. Separate controls change
the call length, callee target, ABI return column and expected return address,
or remove the word observations. Register numbers follow the
[x86-64 SysV ABI](https://gitlab.com/x86-psABIs/x86-64-ABI). This
opt-in test samples one body PC per program. It does not test every
instruction, an operating system unwinder or `.eh_frame`.
