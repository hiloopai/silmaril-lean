# Calls

Import [Thms](Thms.lean) for the bridge or [Defs](Defs.lean) for the opt-in
IRSB runner. Existing SQLite runners and their checked terminal RET remain
unchanged. No new imports are required by those runners.

## Contract

Initialize guest.rip to the entry and expected to a singleton external return
address. Supply the architectural linkage separately. An empty expected list
means execution already finished, even with zero fuel. Each active step spends
one block of fuel and requires a unique block at RIP. Faults expose only the
first diagnostic. Unvisited blocks are unchecked.

Block wraps the original Vex.Raw.Block. Only Ijk_Call requires a continuation.
This is supplied metadata, never inferred from instruction length. The body
executes in order with fresh temporaries. Next is evaluated in the resulting
frame, including any memory reads. Snapshot an indirect target before changing
its source if the instruction requires that ordering. All transfers set RIP.
Call pushes the supplied address on the validator list. Return checks the
computed target against the head and pops it. Neither hint writes linkage,
adjusts RSP, restores registers or supplies a missing target. AbiHint is ignored
including its operands. Ordinary conditional exits use the existing
single-exit evaluator anywhere in the body. Taken exits preserve expected,
skip subsequent statements and bypass terminal validation and evaluation.
Untaken exits retain the frame including guard reads. Guest values should
be initialized as unsigned words. Memory retains Codec.Layout bounds and event
tags. Full-width little-endian loads are supported into declared temporaries.

## Correspondence and limits

[PCode](PCode.lean) defines the normalized dialect and its original
pstep and pexecute semantics by lowering onto the checked IRSB evaluator. It uses guest offsets, SSA unique indices,
word arithmetic and one-bit equality guards. IMARK and ABI hints preserve
source annotations. Code.slots retains the full source width list including
unused declarations. CALL and CALLIND carry validator metadata alongside
the target. Both terminal dispatchers share transfer validation. These
results establish no equivalence with an independent raw Ghidra p-code
interpreter or SLEIGH lift.

[Independent](Independent.lean) supplies a second interpreter for the same
normalized syntax. It reads operands, checks destinations, sequences operations,
tests side exits and resolves terminal targets directly. It uses Codec.Binary
for eight-byte modular addition, subtraction and equality, with a one-bit
comparison result. VEX operation names are used only for width diagnostics.
No expression or statement lowering or VEX evaluator is used by this runner.

The two interpreters share guest register access, temporary lookup, width and
address bounds, memory primitives (including loadWord), continuation validation
and RIP update in commit, block lookup and the fuel loop. Neither independently
validates those shared primitives. Import [IndependentThms](IndependentThms.lean)
for the following equalities in Calls.Independent.

- step_eq and execute_eq relate the direct runner to pstep and pexecute.
- step_encoded and execute_encoded relate it to expanded wrapped IRSBs.
- step_decoded and execute_decoded cover actual blocks accepted by decodeRaw.

The equalities include failures and complete states for every fuel and input.
IndependentChecks evaluates a nested program directly, including arithmetic
wraparound, a taken exit skipping a store and an invalid return, register and
memory linkage, and separate diagnostic regressions. The original interfaces
and the literal lift regression are unchanged.

[Decoder](Decoder.lean) recognizes wrapped IRSBs. normalize produces Code
Next and decodeRaw produces Code Terminal. normalize_expand and
expand_normalize prove the two inverse laws. raw_image and program_image
characterize acceptance exactly by re-expansion, including all metadata.
step_raw and execute_raw preserve results for every input and fuel, including
complete successful states, memory events, pending continuations and errors.
The commit laws and transfer_commit isolate architectural target evaluation
from validator updates. taken_exit covers arbitrary trailing statements.

Recognition checks syntax only. The decoder accepts word constants, register
reads and temporary references, copies, word addition, subtraction, equality,
little-endian word loads into temporaries, stores, temporary-guarded ordinary
exits, marks, hints and the listed terminals. Other shapes return none even
if the raw runner could execute them. Runtime checks can still fail, including
on invalid declarations or targets. The stack discipline excludes nonlocal
returns. There is no ISA or ABI verification or proof that supplied
continuations equal machine fallthrough.

## Replay

From the repository root with the pinned lean-toolchain binaries on PATH,
the complete closure needs only Lean's standard distribution. In Bash run

```bash
set -eu
export LEAN_PATH=$(mktemp -d)
d=Silmaril/Machine/Ghidra/Varint/VexGhidra
p=Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Calls
for f in ${d%/*}/Codec/{Memory,PCode} "$d/Vex" "$d"/Calls/{Defs,PCode,Decoder} \
         "$p"/{Bridge,Recognition} "$d/Calls/Thms" "$p"/{Lifted,Checks} \
         "$d/Calls/Independent" "$p/Independent" "$d/Calls/IndependentThms" "$p/IndependentChecks"; do
  mkdir -p "$LEAN_PATH/$(dirname "$f")"
  lean -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean"
done
leanchecker --fresh Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Calls.IndependentChecks
```

Lifted, Checks and IndependentChecks print axiom dependencies for all public theorems and regressions.

## Literal lift provenance

[Lifted](../../../../../Proofs/Machine/Ghidra/Varint/VexGhidra/Calls/Lifted.lean)
uses hand-selected AMD64 bytes, pyvex and archinfo 9.2.179, ArchAMD64,
opt_level 1 and otherwise default IRSB options. The first call is rel32,
the second calls RAX. Three RET instructions unwind both links and the
preinitialized external return. Three adjacent codec regions model the
stack words. The artificial layout and initial register values are test
inputs. The proof checks the literal AST execution. Re-lifting is an external
reproducibility check.

With CPython 3.13 on Linux x86-64, run from the repository root. The
generated prefix has SHA-256
`5c5a15fe49159333a3fd52c64b732488f21e1305392adce852516b46531c2e47`.

```bash
set -eu
tmp=$(mktemp -d)
python3.13 -m venv "$tmp/env"
export PYTHONPATH=tools/ghidra-varint/vex-ghidra
"$tmp/env/bin/pip" install --require-hashes -r "$PYTHONPATH/requirements.txt"
"$tmp/env/bin/python" - >"$tmp/lift" <<'LIFT'
from export_vex import check_packages, render_block
import archinfo, pyvex

check_packages()
print("""module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex
""")
for name, addr, code in [("direct",4096,"e8fb0f0000"),("indirect",8192,"ffd0"),
                         ("inner",12288,"c3"),("outer",8194,"c3"),("rootRet",4101,"c3")]:
    b = pyvex.IRSB(bytes.fromhex(code), addr, archinfo.ArchAMD64(), opt_level=1)
    print(f"-- {addr:#x}: {code}")
    print("\n".join(render_block(name,b)))
LIFT
p=Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Calls
sed '/^-- End generated blocks/,$d' "$p/Lifted.lean" | cmp - "$tmp/lift"
sha256sum "$tmp/lift"
```
