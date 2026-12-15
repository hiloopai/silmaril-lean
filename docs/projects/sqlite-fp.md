# Floating-point summaries for SQLite machine SSA

**Neel Krishnaswami** wrote [ssa-v2](https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033).
[MachineIR](../../tools/sqlite-machine-ir/README.md) uses his
[intrinsically typed λ_iter syntax](https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Iter/Syntax.lean),
published with his permission. See the [attribution and third-party notice](../../NOTICES/KrishnaswamiSSA/README.md).
The summary language, backend, rewrite proofs and SQLite example here are
new Silmaril work. They make no corrections to Krishnaswami's calculus.

## What can be rewritten

Import [`Silmaril.Machine.SQLiteFP.Thms`](../../Silmaril/Machine/SQLiteFP/Thms.lean).
Names below are in `Silmaril.Machine.SQLiteFP`. The
[definitions](../../Silmaril/Machine/SQLiteFP/Defs.lean) depend only on the
MachineIR definitions and can be used without proof imports.

* `summarize? op` returns a first-order `Summary` for each `prim (.scalar i) n`
  or `prim (.relative i) n`. It declines all other operations. `certify? op`
  packages the summary with a proof of equality to `op.eval` on every input.
  Given `h : summarize? op = some p`, use `rw [summarize?_sound h]`.
  `eval_scalar` and `eval_relative` specialize the rewrite without a premise.
* `p.rhs.delta s` reads the entry snapshot. On success `Delta.apply`
  installs parallel assignments and advances RIP. Its projection lemmas
  simplify register reads, flags, FS base, memory and MXCSR, including fields
  with no assignment. `read_after_store` forwards a lane through a completed
  store to the same operand, retaining the read-permission test. This applies
  to the MOVSD spill and reload at `0x12c42` and `0x12c48` in
  [`kahanBabuskaNeumaierStep`](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L136151).
* `foldlM_eval` composes known operations and stops on the first error.
  For a code table, use `checkedStep_eq` or `run_succ` with lookup, current
  fetch, validation and summary evidence. `resume` invokes the continuation
  only on retirement. Every later transfer still checks executable memory.
* `backend_sound` discharges the premise for this backend in
  [`MachineIR.Rewrite.select_sound`](../../Silmaril/Machine/MachineIR/Rewrite/Thms.lean).
  `step_eq` equates `MachineIR.Rewrite.step [backend] t` and
  `MachineIR.checkedStep (MachineIR.lookup t)`, including refusals.
  Rewrite with this equality under `MachineIR.run` to use
  [`MachineIR.SSA.program_iff`](../../Silmaril/Machine/MachineIR/Thms.lean).
  The backend leaves the integer examples `sqlite3_str_length` at `0x10060`
  and `pthreadMutexEnter` at `0x15590` to MachineIR.

## Semantic boundary

The [soundness proofs](../../Silmaril/Proofs/Machine/SQLiteFP/Sound.lean)
compare the summaries with the typed [scalar ISA](../../Silmaril/X86/Float/Semantics.lean)
and [RIP-relative adapter](../../Silmaril/Machine/MachineIR/Operands.lean).
The right-hand sides contain no calls to either instruction executor.

| Typed source | Summary computation |
|---|---|
| Register MOVSS/SD, loads, stores | Merge a low lane, zero the upper lane on load, or write the little-endian lane bytes |
| Arithmetic, conversions, comparisons | Use the ISA's `Scalar` values and detected exceptions with the entry MXCSR. Write a lane, a width-adjusted GPR, or comparison flags |
| Packed moves and logic in the scalar grammar, MXCSR transfers | Copy or combine 128 bits, check alignment for packed memory reads, check reserved control bits on load |
| RIP-relative load, COMISD, arithmetic | Read binary64 at entry RIP + (8 + sign-extended disp32), modulo 2⁶⁴. Eliminate the adapter's temporary RAX and retain the original GPRs |

`scalar` advances by the canonical encoding length and `relative` by eight,
as the typed executors do even for an unvalidated primitive with incorrect
length metadata. Use the byte validator before applying a rewrite to code.

A failed data access yields `Stop.scalar Fault.memory`. Alignment,
reserved-bit and SIMD faults remain distinct. Operand reads precede arithmetic.
An unmasked pre-computation exception reports MXCSR with the pre-computation
flags recorded. Otherwise an unmasked post-computation exception reports all
detected flags. On retirement all sticky flags accumulate. `guarded_fault`
and `guarded_masked` simplify these cases. The proofs assume neither default
rounding nor masked exceptions. Numerical results, NaNs, subnormals and
exception priority inherit the [Silmaril SSE profile](../../Silmaril/Numeric/Float.lean)
and the model limits documented in the scalar ISA.

## A checked two-instruction prefix

In [`sqlite3VdbeIntegerAffinity`](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L85989),
the conversion to an integer includes a range check.

| ELF VA | Bytes | Operation |
|---|---|---|
| `0x11c0c` | `f2 0f 10 0d 84 f0 0d 00` | Load the bound at `0xf0c98` into XMM1 |
| `0x11c14` | `66 0f 2f c8` | Signaling comparison of XMM1 with XMM0 |

[`Affinity.run_add_two`](../../Silmaril/Machine/SQLiteFP/Affinity/Thms.lean)
rewrites a checked run of `k + 2` instructions to
[`Affinity.testBound`](../../Silmaril/Machine/SQLiteFP/Affinity/Defs.lean)
and an arbitrary `k`-step continuation. It needs the entry PC, two table rows
and the current fetches at both PCs. The load leaves memory unchanged.
Both byte validations are kernel proofs. The load bias is arbitrary.
The bound comes from memory, without assuming the file value
`0xc3dfffffffffffff`. On retirement the combined update zeroes the high half
of XMM1, sets comparison flags and MXCSR, and resumes at bias + `0x11c18`.
On a stop MachineIR exposes a fault payload only. This fusion concerns that
observable result and makes no claim about intermediate state visible to a
hardware exception handler.

## Coverage and reproduction

The [SQLite authors](https://sqlite.org/copyright.html) supply the
[3.54.1 amalgamation](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c).
The [receipt](../../corpus/elf/sqlite/x86_64/receipt.json) specifies GCC
14.2.0-19 and GNU binutils 2.44. The little-endian ELF64 x86-64 SysV LP64
[`libsqlite3.so`](../../corpus/elf/sqlite/x86_64/libsqlite3.so)
has SHA-256 `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.

| Static instruction sites | Scalar | Relative |
|---|---:|---:|
| Moves, loads and stores | 130 | 45 |
| Arithmetic including minimum | 36 | 29 |
| Comparisons including mask output | 59 | 16 |
| Conversions | 104 | 0 |
| Bitwise logic | 5 | 0 |
| **Summarized / classified** | **334 / 334** | **90 / 90** |
| Distinct exact slices | 152 | 90 |

All 424 selected sites have summaries. Of the 3,997 primitive sites in the
215,082-site sweep, 3,573 use other families and are outside this backend.
The kernel checks the family, existence and length of a summary for each
distinct supplied slice. The ELF digest, offsets, disassembler boundaries,
multiplicities and enumeration are external checks. There is no proof of
hardware correspondence, reachability, C equivalence or the entire function.

From the repository root, with the pinned toolchain, Python 3.11+ and
GNU binutils 2.44, run the [regressions and axiom audit](../../Silmaril/Machine/SQLiteFP/Checks.lean),
then replay the modules and obtain the inventory.

```sh
lake build --wfail +Silmaril.Machine.SQLiteFP.Checks +Silmaril.Machine.MachineIR.External.Defs
make check CHECK_TARGETS=+Silmaril.Machine.SQLiteFP.Checks
lake env bash -ec '
  ulimit -s 65536
  for f in $(find Silmaril/{,Proofs/}Machine/SQLiteFP -name "*.lean" | sort); do
    m=${f%.lean}
    LEAN_NUM_THREADS=1 leanchecker "${m//\//.}"
  done'
d=$(mktemp -d)
python3 tools/sqlite-machine-ir/inventory.py "$d/inventory"
```

Generate and kernel-check the finite slice certificates outside the checkout.

```sh
python3 - "$d/inventory/instructions.csv" > "$d/Replay.lean" <<'PY'
import collections, csv, sys
with open(sys.argv[1]) as f:
    rows = [(r["path"], r["bytes"]) for r in csv.DictReader(f)
            if r["path"] in ("scalar", "relative")]
assert collections.Counter(k for k, _ in rows) == {"scalar": 334, "relative": 90}
assert collections.Counter(k for k, _ in set(rows)) == {"scalar": 152, "relative": 90}
print("""module
import Silmaril.Machine.SQLiteFP.Thms
open Silmaril.Machine.MachineIR Silmaril.Machine.SQLiteFP
def covered (rel : Bool) (bs : List Silmaril.X86.Byte) : Bool :=
  match compile bs with
  | some op@(.prim src _) =>
    let family := match src with
      | .scalar _ => !rel
      | .relative _ => rel
      | _ => false
    family && (summarize? op).any (fun p => p.size == bs.length)
  | _ => false
""")
for family, raw in sorted(set(rows)):
    rel = "true" if family == "relative" else "false"
    print(f"theorem {family}_{raw} : covered {rel} {list(bytes.fromhex(raw))} = true := by decide +kernel")
PY
lake env lean -DautoImplicit=false -DwarningAsError=true "$d/Replay.lean"
```
