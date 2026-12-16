# DWARF call frame information

Use [Frame.Defs](../../../Silmaril/Dwarf/Frame/Defs.lean) for executable code and
[Frame.Thms](../../../Silmaril/Dwarf/Frame/Thms.lean) for proofs. The namespace is
`Silmaril.Dwarf.Frame`. This model is object-format independent. The Wasm
addr2line API handles source and inline call sites separately.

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

## What the theorems establish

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

* The input is decoded IR. CIE initialization starts with undefined rules and
  accepts edits and padding. The FDE supports location moves, edits, column
  restore and a state stack. CFA register-only and offset-only edits require a
  register-based CFA. A zero advance is inert. Other moves must strictly
  increase the PC without passing the exclusive end. A move to that end emits
  no empty trailing row. A zero code factor, empty range, address overflow and
  stack underflow fail. Unpopped states have no effect at end of stream.
* This scalar profile uses flat 4- or 8-byte words, checked arithmetic without
  wraparound and partial loads of one whole word. The client determines register
  numbering and byte order. Recovery reads the same immutable machine for all
  columns. No ABI defaults, architectural rules, subword or vector registers,
  return-PC adjustment, execution trace or completeness of sampling is inferred.
* Expression rules carry byte blocks. The default evaluator rejects them on
  use. An optional `Evaluator` receives an empty stack for the CFA and the CFA
  as initial scalar for either register expression. The proof is relative to
  that evaluator. It must enforce §6.4.2 restrictions, including no circular
  CFA references or dependencies on other debug sections.
* The IR checks do not certify DWARF byte syntax, relocations or binary layout.
  The separate `.eh_frame` extension, pointer encodings, personality functions,
  signal frames and language-specific unwind data are outside this profile.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Frame.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Tests
```
