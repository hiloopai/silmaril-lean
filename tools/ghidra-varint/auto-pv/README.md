# AutoPV to executable AMD64 VEX

From the repository root, use the pinned Lean toolchain and a Python 3.13
virtual environment on Linux x86-64.

```sh
python3 -m venv /tmp/autopv
. /tmp/autopv/bin/activate
pip install --require-hashes -r tools/ghidra-varint/vex-ghidra/requirements.txt
lake build --wfail +Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs
d=tools/ghidra-varint/auto-pv
lake env python "$d/run.py" "$d/example.json" > output.json
lake env python "$d/test.py"
```

[example.json](example.json) decrements EAX while preserving its high half,
stores and reloads AL through a unique, writes ZF, loops and returns.
Replace the instruction table, entry PC, fuel, registers, layout and memory.
The schema is Lean's derived JSON for [Codec](../../../Silmaril/Machine/Ghidra/Varint/Codec/PCode.lean).
All structure fields are required. Nullary constructors are strings.
Other constructors use a single key with named arguments. Bytes are integers
0–255 or null for uninitialized. Use integer-preserving JSON tools.
The CLI rejects duplicate keys, non-integer numbers, unknown constructors,
missing or extra fields. Ill-formed *programs* such as undefined uniques
are valid inputs. Source faults appear in result.error. Adapter failures
and disagreements exit nonzero. Input is data only.

[Export.lean](Export.lean) calls AutoPV.compile on each instruction and
compares Codec.execute with AutoPV.execute. It serializes the generated
body as ordered rows, omitting unreachable trap continuations. Python
lowers only these rows. Output contains the rows, readable IRSB dumps,
relocations, entry and the complete execution result. To obtain runnable
objects from saved output without Lean or source instructions, use the
following with this directory on PYTHONPATH and the original initial state q.

```python
from irsb import lower
from run import execute
code, labels, entry = lower(output["blocks"], q["pc"])
result = execute(code, labels, entry, q["regs"], q["memory"], q["layout"], q["fuel"])
```

code maps relocated addresses to pyvex.IRSB objects. Only feed lower trusted
exporter output. The C sanity checker can terminate the process on invalid IR.
Every block undergoes IRSB.typecheck and LibVEX sanityCheckIRSB with flatness
required and Ity_I64 guest words. The concrete runner executes these same
PyVEX statements, expressions, exits and next fields. It never consults
the bodies, source table or expected result.

## Execution contract

This backend adapts the arithmetic, unique binding and alias handling of
[Native](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoPV/Native.lean)
to flat SSA and the exact Codec.execute boundary. It consumes compile directly
because Native.translate is partial and emits physical return linkage.
There are no CCalls, Dirty helpers or embedded source operations.

* General registers occupy their AMD64 offsets. Initial values must fit
  unsigned 64 bits. CF, OF, SF, ZF and PF are independent bytes in R10
  through R14, respectively. They need not be Boolean. Each scalar uses
  native integer operations, with masking, sign tests and guarded shifts.
  Each unique write binds an immutable value until overwritten. Uniques
  and VEX temporaries are local to one block.
* One synthetic one-byte IMark per reachable table key. First duplicate
  wins. Labels distinguish arbitrary natural PCs from terminal strings.
  Fuel is charged before lookup. A missing integer address faults on the
  next fetch. A string destination ends the current step immediately with
  success (done) or the named static fault. Earlier memory accesses still
  run and can fault first. Abstract return does not read the stack.
* Ordinary little-endian VEX Load8 and Store8/64 use the runner's checked
  memory interface. It checks backing bounds, then buffer/result/scratch
  containment in that order, then load initialization. Each successful
  access appends one event. Writes are staged in a copy. Only the first
  diagnostic escapes on failure. Like Codec.execute, this entry does not
  impose the invocation wrapper's layout-validity check.

## Limits

The input dialect is Codec.Instr. This driver does not lift binaries or
translate arbitrary upstream VEX back to p-code. The register profile,
host memory, Lean recursion and integer limits, Python JSON digit limits
and LibVEX allocation limits constrain external runs. Use resource limits
for untrusted files. No host addresses are dereferenced by guest loads.

[AutoPV.program](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoPV/Thms.lean)
covers the Lean translation. JSON, Python lowering, PyVEX/LibVEX and the
concrete VEX runner are outside that proof. The CLI checks equality for
the supplied state and fuel. Structural validation alone does not establish
equivalence. Execution here uses the subset runner, with no JIT, angr or
machine-code execution. Another engine must supply the same memory and
terminal ABI and preserve memory access order, including unused loads.
