# Flat p-code to an executable VEX graph

Import AutoFlat.Defs for execution and AutoFlat.Thms for proofs. Build with
`lake build +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Tests`.
Dependencies are the repository's Vex, Codec memory and AutoVP modules
and the pinned Lean toolchain. No external driver is needed.

## Contract and composition

Map AutoFlat.block over any list of address/operation-list pairs and
run AutoFlat.execute. The unconditional program theorem equates the
complete Except result with AutoVP.PCode.execute for arbitrary layout,
fuel, PC, guest and caller. Label correctness holds even for arbitrary
incoming unique cells. Labels lifts it through forward skips, and program
through first-match address lookup and fuel induction. Errors discard state
as in the source. Success includes the full ordered caller event log.

AutoFlat.roundTrip takes a Vex.Mode and a list of Vex.Raw.Blocks, lowers
with AutoVP.PCode.program and compiles the result. AutoFlat.roundTrip_of
composes program with AutoVP.pcode_correct_of. Its sole extra premise is
AutoVP.PCode.Task.allocation, a global backend theorem for all inputs.
At the pinned peer revision this remains open. Supply that theorem once
to specialize roundTrip_of. No per-program premise or syntax recovery
is needed. This covers the repository model only.

## Graph execution profile

A block is a list of internal labels. Each label contains Vex.Raw.Stmt
and Raw.Expr syntax, width metadata and a terminal graph transfer.
The graph has its own executor. It is not a stock LibVEX IRSB or a
claim about arbitrary upstream VEX. No flat opcode or operand record
is retained by a label. The runtime shares Frame and Action data types,
Guest.read/write, evalOp, evalFlags, evalCondCode and Codec.load/store.
It never calls PCode.step, arithmetic, walk, execute or a source decoder.

* Local forward edges skip the specified number of subsequent labels
  without consuming block fuel. Constant branch distances use saturating
  distance minus one. Falling off the list faults with badNext. External
  edges update RIP and dispatch with one less block of fuel. Exit tests
  nonzero and otherwise advances one label. Ret stops without reading a
  return address. Trap carries the exact VEX fault.
* WrTmp 0 and 1 capture the right and left operands in that order.
  WrTmp 2 binds a result before any destination write. These locals
  reset at each label. IDs at least 3 denote mutable block-local cells
  keyed by ID minus 3, with latest-write lookup and badNext on absence.
  GET and PUT use numeric guest offsets. RIP writes bypass width checks.
* Widths and values are arbitrary naturals. Constants are unchecked.
  Statement metadata supplies the guest write width, store width, or
  scalar input width at result binding. It is not a stock SSA type
  declaration. Binary native operators take the first input width for
  both values. Comparisons retain their numeric bit as the result.
  Byte loads and little-endian stores thread caller state in order.
  Store size is the value width divided by eight.
* COPY uses RdTmp. AutoFlat.native and widen select standard arithmetic,
  bitwise, comparison and widening Iops evaluated by Vex.evalOp.
  Other widths and operations use the pure scalar functions listed in
  AutoFlat.helper. CCall return width supplies the destination width.
  Extraction divides by a power of 256 and truncates to at least eight
  bits. Shifts accept arbitrary counts, unlike Vex.evalOp. Unknown
  operators fault after operand reads. Invalid arity faults before reads.
* flat_check_shift reads one count and faults at or above the bound
  supplied by statement metadata. flat_condition reads the three flag
  inputs, evaluates flags, then reads and evaluates the condition code.
  This delayed read preserves fault priority. flat_invalid faults with
  badNext. These private calls are defined by read, result and helper.
  They are not installed external C functions.

See [AutoVP](../AutoVP/README.md) for the general base VEX lowering
and Ghidra export. [AutoPV.IRSB.reverse](../AutoPV/README.md#choosing-a-reverse-path)
instead recovers Codec.Instr only on its canonical extended IRSB image.
