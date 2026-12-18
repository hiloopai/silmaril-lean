# AutoPV IRSBs to Ghidra

Use only trusted local compiler output. Install the pinned PyVEX wheels
and Ghidra 12.0, JDK 21 and JPype1 1.6.0 as in the
[AutoVP setup](../auto-vp/README.md). Set GHIDRA_HOME to the extracted
distribution. For regeneration and tests, also install pypcode 3.3.3 and
build [AutoPV](../auto-pv/README.md) with the root Lean toolchain.

```sh
d=tools/ghidra-varint
lake build --wfail +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs
lake env python "$d/auto-pv/run.py" "$d/codec/codec.hex" --sleigh hex \
  --pc 192 --reg rsi=300 --require-success > emitted.json
python "$d/chain/pvp.py" emitted.json chained.json --require-success
lake env python "$d/chain/pvp_test.py"
```

The second process needs only entry, labels and irsbs from emitted.json.
Supply regs, memory, layout, pc and fuel in request or a separate
`--context initial.json`. The original request also works as context.
Program, generated body rows and saved result are ignored. The entry
must relocate the supplied PC. Success returns result.regs and
result.memory. A modeled fault returns result.error and prints the
diagnostic. --require-success also exits 1 on any fault, including zero
fuel. Invalid shapes fail translation. There is no comparison with
a saved result in the chain driver.

## Physical handoff

The closed reader reconstructs real PyVEX objects from the pinned
AutoPV display grammar and requires byte-for-byte identical rendering.
It does not evaluate text or send file data to LibVEX's C sanity checker.
With this directory on PYTHONPATH, `pvp.chain(code, labels, entry, context)`
accepts the materialized objects from `irsb.lower` directly. Use a
dedicated process for this adapter. Both paths compile the actual flat
IRSB statements, exits and next expressions. Only the test generator
uses Lean, SLEIGH and upstream lowering on trusted fixtures.

Output includes the relocation table and the raw Ghidra program and
host context in the [AutoVP engine format](../auto-vp/README.md#raw-p-code-and-host-contract).
The engine constructs actual PcodeOp and Varnode objects and runs
PcodeExecutor. SSA reads snapshot guest values. Unary and binary
operations use native p-code, including INT_NEGATE for Not64. Local
branches implement selection. One block consumes one fuel unit.
External transfers use relocated RAM addresses. The first supplied
instruction at a duplicate source PC was already selected by AutoPV.
Missing numeric successors fault on the next fetch, after the fuel
check. Terminal labels become RETURN or a diagnostic CALLOTHER in
the current block. There is no implicit call stack or RET memory read.

Mutable guest words occupy persistent unique slots. The independent
R10–R14 flag carriers CF, OF, SF, ZF and PF use the engine slots named
ccOp, ccDep1, ccDep2, ccNdep and rsp respectively. Codec RSP is
immutable and compiled as its supplied constant. Regenerate if it
changes. Alias masks and high-half preservation come from the IRSB
operations. RIP is reserved for relocated engine control. The existing
host checks Codec regions and initialization around native byte LOAD
and byte/word STORE, preserving the event prefix, access order and
first fault. No layout-validity guard is added.

This external adapter is tested, not formally proved. Its grammar is
specific to AutoPV's AMD64 flat SSA profile and PyVEX 9.2.179. It is
not a general VEX frontend or a security boundary. The regression suite
compares complete results against the upstream Lean-checked emitter,
changes emitted operations independently, and exercises both branch
paths, SQLite encoding and decoding, aliases, fault ordering and fuel.
