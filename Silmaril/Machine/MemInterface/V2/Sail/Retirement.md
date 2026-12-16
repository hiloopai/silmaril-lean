# MachineIR retirement through Sail

**Neel Krishnaswami** authored the intrinsically typed λ_iter syntax in
*ssa-v2* at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notices](../../../../../NOTICES/KrishnaswamiSSA),
[MachineIR export](../../../MachineIR/Iter.lean) and
[Sail request contract](Control/Defs.lean). The interpretation and
equivalence proofs below are new Silmaril work. They make no correction
to the upstream syntax.

Import [Retirement.Thms](Retirement/Thms.lean). Names below are relative
to `Silmaril.Machine.MemInterface.V2.Sail.Retirement`.

## Observation

For a table whose entries contain symbolic BIR operations, `run_iff`
identifies the **successful** result of exactly `k` checked MachineIR
retirements with a completing Sail run. The snapshot contains the complete
process address space, core registers, flags, instruction pointer, XMM
file and MXCSR. The Sail heap additionally agrees at every backing byte.
The global data word is existential in this comparison. The theorem holds
for each of SC, drained TSO and RA. The control graph uses only one
hardware thread. There is consequently no race under either detector
(`no_fault`, `checked_iff`).

`ssa_iff` connects the same observation to the actual lexical
`MachineIR.SSA.program` in any environment with the input snapshot at
index zero. `iter_iff` uses the existing structural readback of the
intrinsically typed `MachineIR.Iter.program`. The meaning being compared
is evaluation of that readback. No general equivalence of λ_iter terms
or unrestricted machine programs is asserted.

## Where the word comes from

The [control graph](Retirement/Defs.lean) revalidates code at each
instruction boundary. It uses the current executable mapping, fetched
bytes, row equality and the existing compiler validator. A residual BIR
statement list carries the real expression environment and SSA slots.
Loads and pops take the bytes from the successful typed Sail reply.
Stores and pushes issue exactly the encoded bytes and update the snapshot
used by the following fetch. Alignment, arithmetic and condition checks
use the BIR interpreter. Instruction fetch and these checks are private.

`read_iff` separates byte availability from the process permission check.
`write_heap` equates process writes with whole Sail stores, including
the unchanged off-span bytes. `extract` and `recover` compare successful
statement transitions in both directions. `lower` constructs the typed
requests, schedule and memory execution. `lift` reconstructs a successful
checked machine run from a completing Sail run even for a mixed table,
since only BIR rows can enter the graph.

`push_example` fetches and validates opcode `0x50` from a read-only
executable mapping. With RAX equal to 7, PUSH decreases RSP from 24
to 16 and issues exactly one little-endian eight-byte store. The stack
slot is writable and initially has no backing bytes. The checked proof
covers all three Sail bases.

## Limits

Different statements can have different widths. Each data statement issues
one span with no interleaving. This says nothing about hardware atomicity
or concurrent execution of multiple BIR statements within an instruction.
The graph handles no residual `.prim` instructions or locked RMWs.
Faults, refusals and failed checks produce no successful retirement here.
Their distinct MachineIR error values are outside the observation. A
successful finite budget is independent of program termination or fairness.

## Checking

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Retirement.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.Retirement.Thms
```
