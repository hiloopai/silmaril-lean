# SQLite SIMD summaries for Neel Krishnaswami’s SSA

**Neel Krishnaswami** authored [ssa-v2](https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033)
and its [intrinsically typed λ_iter syntax](https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Iter/Syntax.lean).
Silmaril publishes the adaptation with his permission. See the
[attribution and third-party notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The SIMD interpreter, equivalence proofs, lane projections and application
below are new Silmaril work. They make no corrections to the upstream calculus.
[MachineIR](../../../tools/sqlite-machine-ir/README.md) instantiates Krishnaswami’s
`SSA.Sig` and `SSA.Tm`, threads machine states through the effectful operations
and proves readback to the existing λ-SSA semantics.

## Measured coverage

The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) identifies
SQLite 3.54.1, ELF64 little-endian x86-64 SysV LP64, GCC 14.2.0-19 and
binutils 2.44. The [SQLite authors](https://sqlite.org/copyright.html)
dedicate their code to the public domain.

| Input | SHA-256 |
|---|---|
| [libsqlite3.so](../../../corpus/elf/sqlite/x86_64/libsqlite3.so) | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` |
| [sqlite3.c](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c) | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |

| MachineIR source and executable semantics | Accepted sites | Distinct slices | Observed instructions |
|---|---:|---:|---|
| [simd](../../X86/Sse9/Defs.lean) | 2,957 / 2,957 | 1,052 | MOVAPS/UPS, MOVDQA/DQU, MOVD/Q, PXOR, XORPS, PUNPCKLDQ/LQDQ |
| [sse2](../../X86/Features/Ext/Sse2/Semantics.lean) | 56 / 56 | 41 | PADD{B,W,D,Q}, PSUBD, PCMPEQD, PAND, POR, PSHUFD, PSRLDQ, PINSRW, PEXTRW |
| [packed](../../X86/Features/Ext/SsePacked/Semantics.lean) | 49 / 49 | 39 | MOVHPS, MOVHLPS, PCMPGTD, PSHUFLW, SHUFPD, RIP-relative XORPD |

All 3,062 sites have a rewrite. Of the 3,997 original primitives, 935 belong
to other families. The 211,085 BIR sites are also outside this backend.
The inventory counts disassembled sites including padding. Lean checks
acceptance and the expected family on the 1,132 distinct slices. Hashing,
ELF extraction, instruction boundaries, multiplicities and symbol attribution
are external to those proofs. Coverage does not establish reachability,
termination, equivalence to C or correctness on hardware.

## Interface

Import [Defs](Defs.lean) for execution or [Thms](Thms.lean) for proofs.
Names below are under `Silmaril.Machine.SQLiteSIMD`.

- `summarize op` constructs a first-order `Summary` with a length and one
  `Effect`. `certify op` also returns the proof of equality on **every** input.
  `fromBytes` uses the exact MachineIR decoder. `fromBytes_source` identifies
  the decoded instruction and proves equality with its typed execution.
- `Input.read` checks alignment before the permission-checked read.
  `Combine.eval` applies pure bit-vector operations to values from the entry
  state. `Effect.compute` returns a stop or one `Write`. `Write.commit` advances
  RIP and updates a register or memory. Register self-XOR becomes `.clear`.
  Legacy `.alignment` and `.memory` remain distinct from packed
  `.generalProtection` and `.dataFault`. `retirement_frame` records preservation
  of flags, FS base and MXCSR. The [wide-state proof](../../Proofs/Machine/SQLiteSIMD/Wide.lean)
  accounts for every XMM register when projecting back from ZMM.
- Use `summarize_sound` to rewrite `Op.eval`, or `simd_sound`, `sse2_sound`
  and `packed_sound` for `Source.exec`. `checkedStep_summary` keeps fetch and
  validation. `run_summary` composes a certified slice with a checked suffix.
  `eval_vector_read`, `eval_vector_fault`, `eval_vector_reg`, `eval_clear` and
  `commit_xmm` expose outcomes and register aliasing.
- `sse2_lane` and `packed_lane` eliminate the two different packing folds.
  Derived rules include `lanewise`, `add_lane`, `shuffle32_lane`, `insert_lane`,
  `pcmpgtd_lane`, `pshuflw_lane` and `shufpd_lane`. Bounds exclude truncated
  lanes. Signed comparison yields an all-ones or zero lane.
- Install `backend` in [MachineIR.Rewrite](../MachineIR/Rewrite/Thms.lean).
  `backend_sound` discharges its composition premise. `step_eq` and
  `program_iff` specialize checked execution and λ-SSA evaluation to this
  backend alone. All legacy Sse9 forms are supported. The other two
  translators accept the operand families listed in [Defs](Defs.lean).
  Unhandled forms return `none` at translation time, including packed
  floating arithmetic, conversions and approximate reciprocals. Selection
  falls through to the next backend or the original executor, preserving
  exceptional and unmodeled outcomes. MachineIR’s sequential profile and
  feature assumptions apply.

## Worked slice

[Shm.run_mask](Shm/Thms.lean) composes three consecutive rows in
`unixShmLock`. [Shm.Loaded](Shm/Defs.lean) requires table entries and successful
fetches of these bytes in the initial memory, at any load bias.

| ELF VA | Bytes | Operation |
|---|---|---|
| `0x26fcd` | `f2 0f 70 c3 00` | PSHUFLW XMM0, XMM3, 0 |
| `0x26fd2` | `66 0f db d0` | PAND XMM2, XMM0 |
| `0x26fd6` | `66 41 0f 7e 55 12` | MOVD [R13+18], XMM2 |

The four-byte payload is the low 32 bits of XMM2 ANDed with two copies of
XMM3’s low 16 bits. An unsuccessful store stops with `.memory`. Any suffix
fetches from the updated memory. `Shm.source_mask` gives the full result
of the three steps of direct execution. This matches the shape of the
[adjacent mask updates](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L46065-L46066).
The theorem makes no assumption about the origin of the register values
and establishes no lock protocol.

[Checks](Checks.lean) exercises a changed next instruction, a read-only
store, alignment precedence and the RIP-relative mask in `sqlite3AtoF`.
The nullable length read at `sqlite3_str_length+7`, the `pthreadMutexEnter`
tail jump and the version constant in `sqlite3_libversion_number` stay
with the integer lifter. See the [shared examples](../MachineIR/SQLite.lean).

## Reproduce

From the repository root, use the pinned toolchain, Python 3.11+ and GNU
binutils 2.44. The checks audit transitive axiom dependencies of visible
topic declarations, including proofs behind private imports.

```bash
set -eu
make check CHECK_TARGETS=+Silmaril.Machine.SQLiteSIMD.Checks
for file in $(find Silmaril/{,Proofs/}Machine/SQLiteSIMD -name '*.lean'); do
  m=${file%.lean}
  lake env leanchecker "${m//\//.}"
done
lake build --wfail +Silmaril.Machine.MachineIR.SQLite +Silmaril.Machine.MachineIR.External.Defs
d=$(mktemp -d)
python3 tools/sqlite-machine-ir/inventory.py "$d/inventory"
python3 - "$d" <<'PY'
import collections, csv, pathlib, sys
d = pathlib.Path(sys.argv[1])
with (d / 'inventory/instructions.csv').open() as f:
    rows = [r for r in csv.DictReader(f) if r['path'] in {'simd', 'sse2', 'packed'}]
assert collections.Counter(r['path'] for r in rows) == dict(simd=2957, sse2=56, packed=49)
sites = {int(r['va'], 16): r['bytes'] for r in rows}
assert [sites[p] for p in (0x26fcd, 0x26fd2, 0x26fd6)] == ['f20f70c300', '660fdbd0', '66410f7e5512']
slices = sorted({(r['path'], r['bytes']) for r in rows})
assert collections.Counter(p for p, _ in slices) == dict(simd=1052, sse2=41, packed=39)
for start in range(0, len(slices), 64):
    with (d / f'Check{start}.lean').open('w') as out:
        print('module\nimport Silmaril.Machine.SQLiteSIMD.Defs', file=out)
        print('open Silmaril.Machine.MachineIR Silmaril.Machine.SQLiteSIMD', file=out)
        for path, code in slices[start:start + 64]:
            print(f'example : (compile {list(bytes.fromhex(code))}).any (fun op => match op with\n'
                  f'  | .prim (.{path} _) _ => (summarize op).isSome\n'
                  f'  | _ => false) = true := by decide +kernel', file=out)
PY
for file in "$d"/Check*.lean; do lake env lean -DwarningAsError=true "$file"; done
```
