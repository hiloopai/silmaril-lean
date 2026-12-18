# Execute Lean-generated VEX translations in Ghidra

Use the root lean-toolchain, Python 3.10+ (tested on 3.13), JPype1 1.6.0,
JDK 21 and the extracted [Ghidra 12.0 release](https://github.com/NationalSecurityAgency/ghidra/releases/tag/Ghidra_12.0_build).
The ZIP SHA-256 is
`af43e8cfb2fa4490cf6020c3a2bde25c159d83f45236a0542688a024e8fc1941`.
From the repository root, with a Python virtual environment active, run

```sh
pip install JPype1==1.6.0
export GHIDRA_HOME=/path/to/ghidra_12.0_PUBLIC
export LEAN_PATH=$(mktemp -d)
d=tools/ghidra-varint/auto-vp
sh "$d/build.sh" "$LEAN_PATH"
python "$d/run.py" --require-success "$d/example.json" /tmp/program.json
python "$d/test.py"
```

[example.json](example.json) is a complete request. Replace blocks with any
list of [Vex.Raw.Block](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean)
values in Lean's derived JSON format. Constructors have a single key whose
value contains the named fields. Nullary constructors are strings. Include
all structure fields, even defaults. Bytes are null or 0–255. Guest slots
must be unsigned 64-bit words. This restriction excludes out-of-range initial
Nat values admitted by the formal Guest structure. Program literals and
diagnostic payloads have no such restriction. The CLI rejects duplicate keys,
nonintegral numbers, unknown fields and malformed constructors. Input is data.
Use resource limits for untrusted files, especially fuel, nesting and number
sizes. Ordinary Python, Lean and JVM resource and parser limits apply.

[AutoVPIO.translate](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoVPIO/Defs.lean)
serializes AutoVP.PCode.program and runs Vex.execute and AutoVP.PCode.execute.
The CLI writes output only after Ghidra agrees with both on the first fault
or the entire guest and caller state, including ordered events. This is a
per-run differential check. [AutoVP.pcode_correct](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoVP/Thms.lean)
proves the base Lean translation. The external adapter is unproved.

## Raw p-code and host contract

Output contains program, context and result. Each block has address, ops and
faults. Operations are [mnemonic, output or null, inputs]. Varnodes are
[space, unsigned offset, byte size]. From Python with this directory on the
import path, engine.materialize(block) returns a Java list of actual PcodeOp
objects. engine.execute(program, context) replays trusted output without Lean
or VEX syntax. Keep mode fixed because the Lean allocator specializes it.
Replay and materialization are for trusted generated artifacts only.
Opcode/monitor consistency checks do not authenticate an artifact or make
arbitrary p-code safe to execute. To validate a saved artifact, regenerate
it from the original source request with run.py and compare the complete
files. Never replay untrusted output.

* The language is x86:LE:64:default. Guest offsets are unrelated to Ghidra's
  architectural register numbering. They occupy persistent unique bytes below
  256. Lean unique offset u becomes 256+2u. Expansion scratch occupies the
  intervening eight-byte slots. Boolean values occupy one byte. LOAD and STORE
  use the language's RAM space ID.
* Ghidra PcodeExecutor executes standard instructions, including relative and
  external branches and RETURN. The host selects the first block at the PC,
  charges one fuel per block, copies a taken external destination into guest
  RIP and stops at RETURN. Block keys retain full natural numbers. Ghidra
  sequence addresses use their low 64 bits. Code is separate from data RAM.
* The adapter expands shift checks and AMD64 lazy conditions into native
  arithmetic and local branches. The only remaining CALLOTHER uses the first
  index after language userops. auto_vp_fault(index, optionalValue) terminates
  with the indexed block-local [diagnostic, optionalField] and fills that
  field from the unsigned operand when present. No partial state escapes.
* RAM accesses are staged through Ghidra's byte state. The host enforces
  [Codec.region](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean)
  in buffer/result/scratch priority order, checks initialization, and commits
  one event per successful access. Ghidra performs the transfer. For layouts
  admitting a word across the end of Ghidra RAM, the host stages that STORE
  at zero and commits at the original logical address. No layout validity
  check is added. The checked RET suffix uses the model's abstract linkage.

## Live PyVEX input (base VEX)

With the setup above, install the repository's hash-pinned wheels (tested
on CPython 3.13 Linux x86-64). This example loads a byte through RDI,
compares it with zero, conditionally adds five, stores AL through RSI and
returns through the abstract linkage.

```sh
pip install --require-hashes -r "$d/../vex-ghidra/requirements.txt"
python -c 'open("/tmp/demo.bin","wb").write(bytes.fromhex("0fb607 4883f800 7404 4883c005 8806 c3"))'
python "$d/lift.py" /tmp/demo.bin "$d/context.json" /tmp/lifted.json \
  --start 0 --start 9 --start 13 --source /tmp/source.json
python "$d/test_lift.py"
```

The example returns RAX = 259 with a load of 254 at 16 followed by a store
of 3 at 32. The test also runs the taken branch with input zero and replays
the serialized p-code independently. For another raw image, specify its
load address with --base and enumerate absolute block starts with --start.
The default lifts only context.pc. Missing successors fault when reached.
There is no executable loader or automatic control-flow discovery.

For an ordered iterable of existing AMD64 pyvex.IRSB objects, put this
directory on PYTHONPATH and call

```python
from lift import base_request
from run import translate

request = base_request(irsbs, context)
artifact = translate(request)
print(artifact["result"])
```

The [extractor](../vex-ghidra/export_vex.py) checks installed versions and
renders the original expressions and statements. A closed literal reader
converts those constructors to JSON without evaluating Lean or Python.
The adapter checks PyVEX typing and preserves the type table, statement
order, next expression, jump kind and IP offset. This is the repository's
Raw projection, which omits metadata such as CCall addresses and register
parameter counts. Agreement concerns the modeled executions, without a
claim of equivalence to machine execution or arbitrary LibVEX helpers.

Extraction rejects noninteger types and unrepresented nodes such as Dirty
with block and location diagnostics. Base ingestion accepts only Ijk_Boring
and Ijk_Ret. Representable but unsupported operations retain their names
and fault when reached, preserving earlier faults and untaken paths.
The lift CLI saves the agreed fault and exits nonzero on execution failure.
NOT RAX lifts to Iop_Not64 and lowers to INT_AND and INT_XOR with a
64-bit all-ones mask. It preserves the lazy flags. NOT EAX still faults
on unsupported Iop_Not32. An unused lazy flag
code can be stored even if evaluating that code would fault.

`lift.extract_blocks(irsbs)` is independent of the execution profile and
preserves Ijk_Call for the Calls adapter. Base execution does not
implement Calls, call stacks or indirect returns.

## Calls profile

```sh
python -c 'open("/tmp/calls.bin","wb").write(bytes.fromhex("e801000000 c3 e801000000 c3 4883f800 7404 4883c005 c3"))'
python "$d/lift.py" /tmp/calls.bin "$d/calls-context.json" /tmp/calls.json \
  --calls --infer-resumes \
  --start 0 --start 5 --start 6 --start 11 --start 12 --start 18 --start 22 \
  --source /tmp/calls-source.json
python "$d/run.py" --require-success /tmp/calls-source.json /tmp/replayed.json
python "$d/test_calls.py"
```

Use either --infer-resumes or explicit --resume arguments. In the example,
--resume 0=5 --resume 6=11 produces the same request and output.
Inference is opt-in and requires --calls. Its Python entry point is
`lift.inferred_calls_request(data, base, starts, context)`. It lifts fresh
AMD64 bytes and rejects duplicate starts. For each Ijk_Call it checks
contiguous instruction marks, zero deltas, lengths from 1 to 15, the
AMD64 IP offset and a nonwrapping end equal to start plus lifted size.
The final instruction must write RSP from a temporary and store the
matching 64-bit fall-through constant little-endian through that same
temporary, with no other effects except temporary assignments and ABI
hints. Unrecognized or ambiguous forms fail ingestion. This check works
for direct and indirect calls and never infers an executed destination,
an external expected address or a missing block.

The explicit live API is `lift.calls_request(irsbs, context, {0: 5, 6: 11})`.
Specify each call block's absolute start and resume. Ingestion requires
exactly the call sites and checks each resume against the nonempty block's
end and the word range. This checks fall-through metadata only. Execution
checks actual return destinations independently. The example calls twice,
branches on RAX, optionally adds five and returns three times. Its initial
RSP is 56. The three eight-byte slots at 40, 48 and 56 sit in distinct
permitted regions. Memory at 56 contains the external destination 1024.

For formal input, run.py selects Calls by the presence of expected. Replace
mode and pc with expected (top first), set guest.rip to the entry, and wrap
each raw block in an object with raw and continuation (null or a natural
number). This path preserves malformed model metadata for execution-time
faults. It does not impose the live lifter's fall-through requirement.
Success returns a Calls.Machine with guest, memory and expected. The CLI
compares Ghidra with Calls.execute and AutoCalls.execute on every run.

[AutoCalls](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/AutoCalls/Flat.lean)
supplies the structured raw rows and exportBlock's aligned Special table.
The exported monitor maps decimal operation indices after expansion to
terminal hints or reject markers. RSP writes are ordinary COPY. Word LOAD
checks the whole region then initialization in ascending address order
and records one event. ABI hints are inert in this model.

The [Calls contract](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Calls/Defs.lean)
stops immediately on an empty expected stack, otherwise charges fuel,
requires a unique block at RIP, and checks layout validity. Ghidra runs
CALL, CALLIND, BRANCH, BRANCHIND, CBRANCH and RETURN. Only a completed
call terminal pushes the declared resume. RETURN compares the executed
destination with the top entry and pops on agreement. A taken ordinary
exit bypasses the terminal and leaves expected unchanged. The monitor
never supplies a transfer destination or performs an implicit stack
memory access. Matching the expected return address does not prove stack
discipline or establish how that address was obtained. Reject markers return Calls errors directly. Other faults
are wrapped in Calls.Error.vex. The same word-sized guest restriction
and external proof boundary apply.

## Agreement and successful execution

For both profiles, run.py defaults to checking agreement. An agreed first
fault produces result.error, a diagnostic on stderr and exit status 0.
Use --require-success to require result.ok as well. An agreed fault then
exits 1 and still saves the diagnostic artifact. A mismatch always fails
before writing the artifact. lift.py always requires success and accepts
the same flag explicitly.

An initially empty Calls expected stack gives immediate modeled success
even with zero fuel and no entry block. Both drivers save result.ok and
report that no work occurred. Default run.py exits 0. Strict run.py and
live lift.py exit 1 because successful Calls execution must run at least
one block. Python callers requiring work should check result.ok and a
nonempty initial expected stack for Calls.

The live regression uses RAX = 0x1234 and distinguishes these base cases.

| Lifted instruction before RET | Agreed result |
| --- | --- |
| MOVZX EAX, AL | Success, RAX = 0x34 |
| MOVZX EAX, AH | badGuestAccess at offset 17, width 8 |
| MOV AL, 1 | badGuestAccess at offset 16, width 8 |
| MOVZX EAX, AX | badWidth 16 on the lifted temporary |
| MOV RAX, [RDI] | badWidth 64 on the data load |

VEX guest offset 16 denotes RAX. Using that offset directly in Ghidra's
native x86 register space selects a different register. Relocation to
persistent unique slots preserves supported low-byte aliases without
extending the source model to AH, narrow writes or 16-bit temporaries.
Base RET abstracts linkage. Calls separately enables checked 64-bit loads
in the specific little-endian WrTmp form.
