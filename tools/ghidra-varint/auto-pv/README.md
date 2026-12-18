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

By default, agreement on a modeled fault counts as equivalence and exits
zero. Add `--require-success` to require successful execution as well.
After all selected engines agree, a fault still produces the same JSON
on stdout, but also prints the diagnostic to stderr and exits 1. This
applies to JSON and SLEIGH inputs, including runs with `--angr`.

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
exporter output.
Every block undergoes IRSB.typecheck and LibVEX sanityCheckIRSB with flatness
required and Ity_I64 guest words. The concrete runner executes these same
PyVEX statements, expressions, exits and next fields. It never consults
the bodies, source table or expected result.

Validation requires a Linux process that can safely fork. A short-lived
child inherits the generated objects and performs both checks. Its exit
releases LibVEX's C allocation arena. The parent requires a successful
exit and explicit completion of the entire batch before returning code.
Small images use one child. Larger images split at block boundaries
with a target of 8192 statements per batch. An oversized single block
is checked intact and can still exceed native capacity. A failed child
raises a validation error in the parent. Use a single-threaded driver.
This isolates allocation lifetime and does not make untrusted IR safe.
The SLEIGH suite repeatedly validates the same full SQLite image eight
times in one parent process.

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

The modeled dialect is Codec.Instr. This driver does not load executables or
translate arbitrary upstream VEX back to p-code. The register profile,
host memory, Lean recursion and integer limits, Python JSON digit limits
and LibVEX allocation limits constrain external runs. Use resource limits
for untrusted files. No host addresses are dereferenced by guest loads.

[AutoPV.program](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoPV/Thms.lean)
covers the Lean translation. JSON, Python lowering, PyVEX/LibVEX and the
concrete VEX runner are outside that proof. The CLI checks equality for
the supplied state and fuel. Structural validation alone does not establish
equivalence. Default execution uses the subset runner, with no JIT or
machine-code execution. Another engine must supply the same memory and
terminal ABI and preserve memory access order, including unused loads.

## Import real raw p-code

After the setup above, install the optional [pypcode](https://docs.angr.io/projects/pypcode/en/stable/)
binding. The importer uses the same x86:LE:64:default language, SLA and
processor-spec hashes, register table and opcode vocabulary as the
[SQLite fixture generator](../codec/regenerate.py).

```sh
pip install pypcode==3.3.3
lake env python "$d/run.py" --sleigh hex --base 0x1000 --fuel 14 "$d/loop.hex" > loop.json
lake env python "$d/run.py" --sleigh hex --pc 192 --reg rsi=300 "$d/../codec/codec.hex" > put.json
lake env python "$d/test_sleigh.py"
```

The first listing sets EAX to 3, subtracts 1, stores AL through RDI,
zero-extends the reloaded byte into ECX and loops on JNZ before RET.
Expect six ordered events with values 2, 2, 1, 1, 0, 0. The second
imports 194 markers and 1,994 operations and enters SQLite put.
Expect RAX = 2 and buffer bytes 82 2c in hex. Both use the same compiler
and differential execution as JSON input. Output also includes the
complete reusable request.

Use --sleigh bin for a flat code byte file. Supply one contiguous span
of instructions without embedded data. Base defaults to zero, PC to
base, fuel to 1000. Numeric options accept decimal or 0x notation.
Use repeated --reg assignments with lowercase full register names
(or cf, of_, sf, zf, pf). RDI starts at 16, RSP at 64, others at zero.
The fixed Codec layout has buffer at 16, result at 32 and scratch at
54 through 63. Backing bytes 0 through 79 start uninitialized.
Use --buffer '82 2c' to initialize a prefix. For SQLite get use --pc 272
and --reg rsi=32. Register overrides do not relocate memory regions.
For another layout extract request from the output and edit its initial
state. Code addresses are independent of data memory.

In Python, sleigh.lift(data, base) returns the Codec instruction table.
sleigh.listing(translation, base, length) accepts live pypcode Translation
objects from that same pinned context. Keep the context alive. Space IDs
are process-local pointers resolved by pypcode. Never synthesize these
objects from untrusted serialized pointers. Pretty-printed listings,
decompiler SSA, ELF loading and other architectures are outside this API.

The importer requires exact IMARK coverage, a nonwrapping exclusive end,
one RAM span per marker, 1/4/8-byte operands, aligned uniques, exact
register name/offset/size triples and 64-bit RAM addresses. An x86
PC-relative jump is already resolved by SLEIGH to an absolute RAM PC.
A constant-space branch counts p-code operations within an instruction
and is rejected. Missing targets (including instruction interiors)
remain missing PCs. Unknown spaces, aliases and opcodes fail import
even in unreachable code. No operation is silently dropped.

SLEIGH INT_NEGATE (bitwise NOT) requires one input of the same byte
width as its destination. Import emits one INT_XOR with a same-width
all-ones constant. It adds no flag writes and retains any following
zero extension, as in NOT EAX. NOT AX fails the width check. NOT AL
still faults on the unsupported byte-register write. The
[Lean lemmas](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoPV/Thms.lean)
prove the bounded scalar identity and the complete lowered NOT RAX
operation. The Python importer and emitted IRSBs are tested separately.

**Selecting --sleigh selects Codec.execute semantics.** Import preserves
representable syntax and operation order. Execution can still fault on
unsupported operand combinations, word loads, nonfinal branches or
register writes. The exact three-operation return is abstract caller
linkage. The restricted memory, unique-cell lifetime and flag ABI above
apply. There is no claim of equivalence to hardware or Ghidra's emulator.
The SLEIGH lift and importer are additional trusted components.

## Optional independent VEX execution

After building the Lean module, use a separate Python 3.13 environment.
[angr 9.2.179](https://pypi.org/project/angr/9.2.179/) pins matching
PyVEX, archinfo and Claripy releases. Pin bitstring and pycparser for
API compatibility. This optional environment has a different pycparser
version from the structural validator's lock file. Other transitive
dependencies are resolved by pip.

```sh
python3 -m venv /tmp/autopv-angr
. /tmp/autopv-angr/bin/activate
pip install angr==9.2.179 pypcode==3.3.3 bitstring==4.3.1 pycparser==2.22
pip check
d=tools/ghidra-varint/auto-pv
lake env python "$d/run.py" --angr --sleigh hex --base 0x1000 --fuel 14 "$d/loop.hex"
AUTOPV_ANGR=1 lake env python "$d/test_sleigh.py"
AUTOPV_ANGR=1 lake env python "$d/test.py"
```

--angr works with either input mode. It adds angr_checked to the output
only after agreement with Lean. [angr_engine.py](angr_engine.py) passes
each emitted object to factory.successors(irsb=block), checks the engine's
IRSB identity and requires one concrete successor. The dummy project byte
is never the program. No input machine code is relifted by angr. The
engine evaluates VEX operations, register accesses, loads, stores and
branches on concrete values. This is interpreted VEX execution.

The adapter still supplies relocation, fuel, abstract return and fault
destinations. Memory hooks share the subset runner's Codec bounds,
initialization and ordered event logic. They do not supply loaded values.
angr maintains its own bytes. The adapter checks each load and every
initialized final byte on success. Backing memory must fit the 64-bit
address space. Faults expose only the first diagnostic. The checks
exercise the shared ABI against Lean, without independently validating
the ABI as hardware behavior. No system calls, OS services, atomics,
device memory, Dirty helpers, physical returns or symbolic paths are
supported. This optional engine and its hooks are outside the Lean proof.
