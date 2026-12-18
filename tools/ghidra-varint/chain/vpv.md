# Saved AutoVP p-code to executable VEX

Use only trusted artifacts from [AutoVP](../auto-vp/README.md).
The handoff needs just program and context. It reads no saved result,
source IRSBs or machine code. It does not invoke Lean, Ghidra or a lifter.
Use the separate [angr environment](../auto-pv/README.md#optional-independent-vex-execution)
with angr and PyVEX 9.2.179. From the repository root run

```sh
python tools/ghidra-varint/chain/vpv.py emitted.json chained.json --require-success
```

Output includes the original result ABI, readable IRSB listings, labels
and a dynamic trace of relocated segment addresses. Labels identify
source block PCs and operation indexes or terminal services. The Python
Program.code table contains the runnable PyVEX objects. Each block is
typechecked and supplied directly to angr's successors method. Execution
checks object identity and requires one concrete successor. The dummy
project byte only initializes the AMD64 environment.

By default the CLI writes modeled faults as results. With --require-success
it still writes the output but exits 1 on faults or an empty Calls stack
that would execute nothing. Unknown operations, unsupported shapes and
inconsistent monitors are adapter errors. This is not an input validator
for arbitrary p-code or a sandbox.

## Runtime contract

* The input is AutoVP's Ghidra 12.0 x86:LE:64:default materialization.
  Each op has an opcode, optional destination and input triples of space,
  offset and byte size. RAM space ID 433 and fault userop 1756 are pinned.
  The block's faults and monitor tables are part of the executable ABI.
  Context.expected is the Calls continuation stack, never a result oracle.
* The [guest slot map](../auto-vp/lower.py) uses AMD64 VEX offsets.
  Logical RIP lives in R15. Other guest slices use native Get/Put.
  Aligned private uniques use little-endian memory at 0x100000 plus
  offset, with definite definitions checked per source block. Scalar
  lowering reuses [AutoPV's VEX builder](../auto-pv/irsb.py).
  INT_NEGATE is bitwise complement. SUBPIECE supports the emitted zero
  byte offset. Expanded flag computations use ordinary scalar operations.
* Constant-space conditional edges skip one COPY or fault userop.
  Every conditional ends its segment. Local destinations and fallthroughs
  start new segments so infeasible angr paths cannot fire memory hooks.
  Taken RAM branches leave the source
  block. Fuel counts source fetches, including failed lookups, with no
  charge for internal segments. Base uses first-match lookup and abstract
  return. Calls checks unique lookup and layout before stepping, supports
  indirect targets, and checks return PCs against the continuation stack.
  A terminal service label carries monitor metadata or a fault descriptor.
  Dynamic diagnostic operands travel in R10.
* Native little-endian loads/stores use a staging word at 0x80000.
  R10 carries the logical address. Hooks check the entire access against
  backing and buffer/result/scratch regions, check initialization, stage
  loads and record one ordered event per access. They verify angr's
  actual loaded or stored value. Private traffic is excluded. Loads are
  bytes or Calls words. Stores are bytes or words. Only the first fault
  escapes. The input state is copied.

The handoff and runtime are tested external adapters. Lean's source
translation proofs do not cover them. No hardware, OS services, arbitrary
userops, symbolic execution or general Ghidra register spaces are supported.

## Regression

Prepare the AutoVP environment with its pinned live lift dependencies,
JDK 21, GHIDRA_HOME and the repository Lean toolchain. Keep that Python
separate from angr's environment. Set VP_PYTHON to its absolute path.
With angr Python active run

```sh
export LEAN_PATH=$(mktemp -d)
sh tools/ghidra-varint/auto-vp/build.sh "$LEAN_PATH"
python tools/ghidra-varint/chain/vpv_test.py "$VP_PYTHON"
```

The producer subprocess lifts local fixtures and obtains Lean/Ghidra
agreement. The consumer strips results before chaining. Tests cover both
outcomes of the load/branch/add-9/store example, nested and indirect
calls, local guards, faults and strict CLI status. Calls side exits test
skipped stores and faulting loads on both paths with one and two fuel units.
Changing the saved
add to subtract changes RAX from 263 to 245. A second mutation checks
complement. SQLite uses one emitted code table for 13 PUT/GET pairs,
checking an independent encoding and decoding the actual written bytes.
