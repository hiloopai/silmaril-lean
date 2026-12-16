# SQLite integer summaries in Neel Krishnaswami’s typed SSA

**Neel Krishnaswami** authored [*ssa-v2*](../../ssa/ssa-v2/README.md).
This application uses revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
His [λ_iter syntax](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean)
is used with his permission. See the [attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md).
[MachineIR](../../../tools/sqlite-machine-ir/README.md) instantiates his
`SSA.Sig` and `SSA.Tm`, with a checked instruction transfer as an effectful
operation. SQLiteInt supplies new Silmaril summaries, proofs and tests for
that transfer. It makes no corrections to the calculus or to the existing
[Silmaril x86 models](../../../Silmaril/X86).

## Result and scope

Of the 215,082 sites in the MachineIR executable-section sweep, 211,085
already lower to BIR. SQLiteInt covers **511 of 511** residual integer
sites. These are 229 distinct byte sequences. The 3,486 primitives in
the SIMD, scalar, relative, SSE2 and packed lanes are outside this backend.

| MachineIR source | Sites | Distinct slices | Typed forms and sites |
|---|---:|---:|---|
| `int` | 480 | 204 | Ext8 ALU immediate 80, MOV 18, MOVX 4. Ext9 TEST immediate 114, word ALU 82, BT 35, ADC 1. Narrow9 word shifts/rotates 49, byte rotate 1, SBB AL 1. LOCK OR 5. REP MOVSQ 11, STOSQ 71, STOSD 8. |
| `baseInt` | 20 | 18 | BT/BTS/BTR/BTC 17, SHLD/SHRD 3 |
| `small` | 8 | 6 | NEG AL/AX 3, CMOVNE word 3, MOVSX byte to word 2 |
| `stringOp` | 3 | 1 | REP STOSB 3 |

[Catalog.lean](../../../Silmaril/Machine/SQLiteInt/Catalog.lean) pairs each
slice with its virtual addresses before load bias. `catalog_size` and
`catalog_unique` certify both counts without duplicates.
`catalog_covered` checks exact compilation and summary selection in the
kernel. `catalog_sound` gives a validated operation and an equal interpreter
for each entry. The external check below binds the pairs to the ELF and
objdump boundaries. This static sweep includes padding and makes no
reachability, C equivalence or whole-library correctness claim.

Three common examples are already BIR. At `0x10060`,
[`sqlite3_str_length`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112)
returns zero for null or reads the 32-bit `nChar` at offset 24.
At `0x15590`, [`pthreadMutexEnter`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244)
tail-jumps to `pthread_mutex_lock@plt` at `0xfae0`. This alone does not
establish mutex ownership. [`sqlite3_libversion_number`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462)
loads 3054001 into EAX at `0x13820` before returning. SQLiteInt declines
these operations. See the [MachineIR examples](../../../Silmaril/Machine/MachineIR/SQLite.lean).

## Using the summaries

Import [`Silmaril.Machine.SQLiteInt.Thms`](../../../Silmaril/Machine/SQLiteInt/Thms.lean).
The [integer backend](../../../Silmaril/Machine/MachineIR/Plan/Integer/Defs.lean) builds a
`Summary` from an entry core, with pure bitvector and flag expressions
and explicit memory effects (`Plan.Integer.Effect`, here `SQLiteInt.Plan`). A load binds a fresh word in
its continuation. The interpreter uses the ISA's permission-checked
`Ext.loadN` and `Ext.storeN`. It never calls an instruction executor.

* `summarize op` returns a plan builder or `none`. `summarize_sound`
  rewrites `op.eval s` on every input. `certify op` returns the builder
  with the equality proof. `source_eq` rewrites the typed source at a
  successful lowering. `Summary.frame` preserves XMM and MXCSR on success.
* `Plan.run_bind`, `Summary.eval_seq` and `eval_pair` compose evaluations.
  Only success invokes the next plan, with the newly written memory.
  This substitution alone supplies no fetch or control-flow evidence.
* Pass `backend` to `MachineIR.Rewrite.step` for checked execution.
  `backend_sound` is the hypothesis required by `Rewrite.select_sound`.
  `step_eq` permits further verified backends in the same list.
  `program_iff` characterizes the bounded lambda-SSA evaluation using
  the rewritten run. `MachineIR.Iter.program_readback` connects that
  program to the intrinsic syntax. Changed code, undecodable bytes,
  invalid rows and other refusals remain distinct from machine stops.
* [Checks.lean](../../../Silmaril/Machine/SQLiteInt/Checks.lean) shows
  the rewrite for `TEST AH,0x10` at `0x11b80`. The results include
  flags, RIP, the whole register file and memory. An unsupported typed
  operand is declined during translation. A runtime fault never triggers
  fallback to another backend.

## Access order and model boundaries

The five `LOCK OR qword [RSP],0` sites are `0x155b4`, `0x15660`,
`0x15684`, `0x2c05b` and `0x2c0f0`. `stackOr_valid`, `stackOr_summary`
and `stackOr_eval` reduce the update to the identity on the value read.
The plan still checks the write and updates logical flags. Its single
`locked` node offers no intervening continuation. MachineIR supplies
sequential memory only. No hardware atomicity, fence, inter-thread
ordering or mutex protocol is proved.

REP assumes DF clear. `rep_zero` bypasses all data accesses.
`rep_progress` proves a single decrement, the resulting RIP and the
destination write footprint on success. A non-final element stays at
the same RIP. Each checked step fetches again and can see changed code
or data. A later fault stops the run. MachineIR's error value contains
no state, so observing the committed prefix requires running that prefix
separately. There is no bulk copy, disjointness assumption, scheduler
or claim of termination. The rewrite is pointwise in the incoming state.

CMOVNE reads memory even when untaken and before testing ZF. The listing
ADC with a memory source reads it before checking CF. Undefined required
flags produce `Stop.flag`, and an out-of-range word double shift produces
`Stop.outsideModel`. The models differ on BT. [Ext9](../../../Silmaril/X86/Ext9/Defs.lean)
clears ZF to `none`, whereas [BaseInt](../../../Silmaril/X86/Features/Ext/BaseInt/Semantics.lean)
retains ZF. The rewrites preserve each executor's choice. The proof is
relative to those models. See the [Intel SDM](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
for the hardware specification.

## Reproduction

The SQLite authors [dedicate SQLite to the public domain](https://sqlite.org/copyright.html).
The [build receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) records
SQLite 3.54.1, GCC 14.2.0-19 and binutils 2.44. The target is ELF64
little-endian x86-64, SysV LP64.

| Input | SHA-256 |
|---|---|
| [`libsqlite3.so`](../../../corpus/elf/sqlite/x86_64/libsqlite3.so) | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| [`sqlite3.c`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c) | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |

From the repository root, use the pinned toolchain, Bash, Python 3.11+
and GNU binutils 2.44. The checks audit transitive axiom dependencies.
The replay rechecks each topic module against its imports.

```bash
set -eu
make check CHECK_TARGETS=+Silmaril.Machine.SQLiteInt.Checks
lake env bash -ec '
  ulimit -s 65536
  for f in Silmaril/{,Proofs/}Machine/SQLiteInt/*.lean; do
    m=${f%.lean}
    LEAN_NUM_THREADS=1 leanchecker "${m//\//.}"
  done'
```

Compare every address and byte against the [MachineIR sweep](../../../tools/sqlite-machine-ir/inventory.py)
of the hash-checked binary.

```bash
set -eu
d=$(mktemp -d)
lake build --wfail +Silmaril.Machine.MachineIR.External.Defs +Silmaril.Machine.SQLiteInt.Checks
python3 tools/sqlite-machine-ir/inventory.py "$d/elf"
cat > "$d/Export.lean" <<'LEAN'
module
import Silmaril.Machine.SQLiteInt.Catalog
meta import Silmaril.Machine.SQLiteInt.Catalog
open Silmaril.Machine.SQLiteInt
public def main : IO Unit := do
  for (bs, sites) in catalog do
    let data := String.intercalate " " (bs.map fun x => toString x.toNat)
    for pc in sites do
      IO.println s!"{pc} {data}"
LEAN
lake env lean -DwarningAsError=true --run "$d/Export.lean" > "$d/sites"
python3 -I - "$d/elf/instructions.csv" "$d/sites" <<'PY'
import csv, sys
from collections import Counter
paths = {"integer": 480, "baseInt": 20, "small": 8, "string": 3}
with open(sys.argv[1]) as f:
    rows = [r for r in csv.DictReader(f) if r["path"] in paths]
assert Counter(r["path"] for r in rows) == paths
sweep = [(int(r["va"], 16), bytes.fromhex(r["bytes"])) for r in rows]
with open(sys.argv[2]) as f:
    catalog = [(pc, bytes(bs)) for pc, *bs in (map(int, line.split()) for line in f)]
assert sorted(sweep) == sorted(catalog)
print(len(sweep), "matching sites")
PY
```
