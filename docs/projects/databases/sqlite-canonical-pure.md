# Canonical validation for SQLite pure functions

Give `Silmaril.X86.PureLeaf.Canonical.validate` the exact final x86-64
function bytes, starting at its SysV entry, and the input positions the
function may read as i32 values. The validator returns `.ok ir` or a
`Rejection`. For a pinned ELF symbol, call
`Silmaril.Elf.LeafBundle.Canonical.validateReceipt` with the artifact,
logical row and existing `RowReceipt`. The receipt adapter requires a
final linked ELF with the register-only, return-slot profile.
[Machine API](../../../Silmaril/X86/PureLeaf/Canonical/Thms.lean) ·
[Receipt API](../../../Silmaril/Elf/LeafBundle/Canonical/Thms.lean)

```lean
module

import Silmaril.Elf.LeafBundle.Canonical.Thms

open Silmaril.X86.PureLeaf.Canonical

example :
    validate ⟨⟨0x1000, [0x89, 0xf8, 0xc3]⟩, 0, .sysv64, []⟩ [.first] =
      .ok (.arg .first) := rfl
```

Use `validate_sound` or `validateReceipt_sound` with the acceptance proof.
Write the specification as `Inputs → BitVec 32` and prove
`AgreesOn domain ir spec` once. Apply `Correct.refine` at each accepted
binary. The domain can constrain the ABI values relevant to the spec.
`Inputs` indexes the six SysV integer register positions, and the
`args` list controls which low words validation can use at entry.
[Worked example and rejections](../../../Silmaril/Elf/LeafBundle/Canonical/Checks.lean)

## What the checker establishes

`validate_relates` connects the whole exact byte decode, the existing
`RegisterOp` syntax and the resulting canonical expression. The byte
gate consumes every instruction through one final RET and checks the
live-CMP rules. Supply an optional `some ops` to reuse a straight-line
body from a typed bundle or a DASL target reference. The checker checks
its instruction correspondence before normalization. The existing
bundle, DASL wire format and acyclic CFG checker keep their own entry
points.
[Typed bundle #5734](https://github.com/hiloopai/silmaril-lean/pull/5734) ·
[DASL bundle #5801](https://github.com/hiloopai/silmaril-lean/pull/5801) ·
[DASL record #5749](https://github.com/hiloopai/silmaril-lean/pull/5749)

Normalization substitutes known low-word values for register reads,
uses the same literal for a move of zero and a self-XOR, drops a zero
LEA displacement and rewrites a live i32 CMP/CMOVGE into a signed
less-than select with the appropriate arms. CMP operands are captured
at the CMP, including when the original register is later overwritten.
XOR and AND invalidate the live comparison. The proof of
`normalize_sound` ties these rules to the register IR denotation.
The signed immediate is extended to i32. The assembly theorem accounts
for the concrete zero-extending writes and for the flags needed to
select a result.

The expression omits addresses, scratch registers and flags. Two
accepted expressions can have literally equal syntax, as the timeout
example does. When expressions differ, a client can prove semantic
agreement on its input domain using `AgreesOn`. Both paths still require
successful validation against each binary. An offered body from another
compiler can fail instruction correspondence even when its normalized
result is the same.
[Source-to-IR precedent #5718](https://github.com/hiloopai/silmaril-lean/pull/5718) ·
[Syntax and semantic profiles #5719](https://github.com/hiloopai/silmaril-lean/pull/5719)

`Correct` quantifies over the modeled initial state at every
`EntryMapped` placement and `CallReady` SysV stack slot. The trace
runs the sequential `X86.Ext.step` machine to its first near return.
The body has no data accesses and RET reads the eight-byte return slot.
RIP is the popped address, RSP advances by eight, memory and FS base
are unchanged, and all registers outside RAX, RCX, RDX and RSP are
preserved. The result is low RAX. The frame allows those scratch
registers and the arithmetic flags to differ across accepted binaries.

This profile supports straight-line i32 MOV, self-XOR, LEA from the first
argument, AND by a sign-extended byte, CMP by a sign-extended byte,
CMOVGE and RET, with destinations limited to EAX, ECX and EDX by
the underlying certificate. It rejects unbound input reads, unsupported
widths or instructions, branches, memory operands and calls. The call
argument defaults to the empty named interface. A nonempty list returns
`.unsupportedCalls` until concrete target and callee contracts can be
composed with the frame. The placement and frame apply to the
repository's sequential instruction model.

## Pinned timeout replay

With both `SQLITE_ENABLE_SETLK_TIMEOUT` and `SQLITE_ENABLE_API_ARMOR`
absent, the SQLite 3.54.1 timeout helper returns 25 for signed
`ms < -1` and 0 otherwise. The GCC body starts with `cmp esi,-1`
and initializes EDX with `mov edx,0`. The Clang body zeroes ECX using
`xor ecx,ecx` before its CMP. They return through different CMOVGE
operands and compute the same canonical expression. The regression
checks that their decoded streams differ, checks both against the
same expression and applies one `timeout_agrees` proof.
[Source](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L190249) ·
[Existing timeout pins](../../../tools/sqlite-pure-leaf/timeout-pins.json)

```sh
python3 -IB tools/sqlite-canonical-pure/replay.py
python3 -IB tools/sqlite-canonical-pure/replay.py --matrix /path/to/build --out /path/to/evidence
```

The first command builds with `--wfail` and kernel-replays the public
theorems, their proofs and the checked-in symbol slices. The second also
reads the two full unstripped 3.54.1 libraries from the existing matrix recipe.
The host verifies the ELF, macro and body digests and uses the existing
inventory reader to check the static symbol, executable section and
file-backed executable PT_LOAD. It screens for executable text
relocations. Lean checks the receipt metadata and validates the complete
body. In the optional replay it checks that the host-extracted records
equal the checked-in records and kernel-replays that evidence.
[Matrix build recipe](sqlite-pure-translation.md#signed-timeout)

The generated C contract in #6364 uses the full typed prototype
`int (sqlite3 *, int, int)`. One `AgreesOn` proof,
`SqliteSourceSpec.Timeout.canonical_agrees`, relates the common canonical
expression to the generated result. `returns_generated` applies that
proof to each #6328 receipt. `returns_with_source` also checks the typed C
invocation and preserves the canonical first-return frame. Low RSI and
RDX supply `ms` and `flags`. The caller supplies an initialized C
`db` value. The ledger records a single GCC and Clang receipt pair
with both proof references.
[Generated source contract](sqlite-source-specs.md#canonical-timeout-across-gcc-and-clang) ·
[Ledger](../../../tools/sqlite-replay-ledger/README.md#cross-build-inspection)

The strict ledger's second milestone covers 68 linked names and 379 exact
entries. The two diagnostic predicates use separate ELF validations with
one downstream result proof per predicate, bringing distinct-stream reuse
to seven pairs. The guarded getter entries retain compiler-specific read
traces and paired result theorems on the shared snapshot domain.
[Second milestone](../../../tools/sqlite-replay-ledger/README.md#second-milestone)

The host reader and SHA-256 checks supply file provenance. The theorem
assumes the supplied receipt, its executable mapping in machine memory,
the admitted stack slot and the declared ABI input interpretation.
The timeout result proof uses the stated source profile as its spec.
The trust boundary follows the existing pinned-artifact replays.
[ELF inventory reader](../../../tools/sqlite-leaf-bundle/elf.py) ·
[Pinned ELF wrapper precedent #6037](https://github.com/hiloopai/silmaril-lean/pull/6037)
