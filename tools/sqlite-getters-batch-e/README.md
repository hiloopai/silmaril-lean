# SQLite 3.54.1 guarded getters

The [row manifest](records.json) binds fourteen complete public function
extents to the matched stock GCC and Clang x86-64 `-O2` shared objects from
[#5510](https://github.com/hiloopai/silmaril-lean/pull/5510). All fourteen
symbols are category C in the fixture's census because they access object
memory. The seven pairs have thirteen distinct bodies. The subtype bodies are
byte-identical. Each other compiler pair has a distinct instruction stream.

Each offset is in bytes from the non-null object pointer in RDI. These are
the object reads in order. Every return additionally reads eight bytes at the
entry RSP. The address and byte width of each read are part of the theorem.

| Export | GCC object reads | Clang object reads | Result |
| --- | --- | --- | --- |
| `sqlite3_stmt_readonly` | 200, 1 byte | 200, 4 bytes | Stored `readOnly` bit, or 1 for null |
| `sqlite3_stmt_isexplain` | 200, 1 byte | 200, 4 bytes | Stored `explain` bits, or 0 for null |
| `sqlite3_stmt_busy` | 199, 1 byte | 199, 1 byte | Non-null and `eVdbeState == VDBE_RUN_STATE` |
| `sqlite3_bind_parameter_count` | 32, 2 bytes | 32, 2 bytes | Signed `ynVar` count as C `int` bits, or 0 for null |
| `sqlite3_value_subtype` | 21, 1 byte, then 23, 1 byte if flagged | Same | Unsigned subtype byte when `MEM_Subtype` is set, otherwise 0 |
| `sqlite3_value_frombind` | 20, 1 byte | 20, 4 bytes | Whether `MEM_FromBind` is set |
| `sqlite3_value_nochange` | 20, 2 bytes | 20, 4 bytes | Whether both `MEM_Null` and `MEM_Zero` are set |

## Entry and result

The machine theorem requires the exact executable symbol bytes mapped at a
single load bias, a SysV AMD64 call entry with an aligned, backed eight-byte
return slot, and lower-canonical code and return addresses. RSP is 8 modulo
16 at the entry. Each active object read requires a nonzero base and a fully
backed, readable, nonwrapping lower-canonical span. Instruction fetch is
checked by the listing law and is separate from the data trace.

The statement null cases need no object span. All three value getters require
a live non-null `Mem`. For subtype, the high byte of the flags is required
unconditionally. The subtype byte is required only when the subtype flag is
set. For readonly, isexplain, frombind and nochange, the two compiler proofs
share a sufficient four-byte little-endian entry domain. The GCC proofs
derive their narrower reads from that same entry memory. The four-byte probes
permit any representation of the trailing bytes visible to Clang, and the
reported value is independent of these bytes.

A finite execution reaches the first plain RET in at most seven instructions
including RET, with at most two object reads. RAX contains the zero-extended
32-bit ABI result. In the signed count case the 16-bit field is first
sign-extended to EAX. RIP takes the return address and RSP advances by eight.
The whole modeled memory, FS base and all other GPRs are unchanged, with
RCX available as caller-saved scratch for Clang nochange. Arithmetic flags
are body-specific. Each [paired theorem](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Thms.lean)
compares the result on the same null status and field snapshot with independent
object pointers, mapped entries, return slots and traces.

The C interpretation assumes live SQLite-owned objects with the pinned
SysV LP64 layout, valid pointer provenance and a stable snapshot for the
duration of the call. The getters take no lock. For statement getters,
the caller must exclude concurrent changes or finalization. The bind count
is the largest bind index, so positional syntax can leave gaps. The machine
theorem includes every 16-bit field representation. A live statement has
the SQLite range for this stock profile. The readonly bit is SQLite's
classification of direct database writes. The explain result for a live
statement is 0, 1 or 2. The nochange interpretation as an unchanged column is
specific to the documented virtual-table `xUpdate` argument. The proofs
report the saved bits in the supplied snapshot. [SQLite C API](https://sqlite.org/c3ref/intro.html)

## Shared field proof

The four getters with differing read widths expose per-image
`*_observation` theorems. Their execution premises require exactly the
span each body loads. For example, GCC readonly reads one byte at offset
200, GCC nochange reads two at offset 20, and their Clang counterparts
each read four. The theorems retain the actual read events and the
body-specific register frame. Each statement null path uses no object
span. [Per-body theorems](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Thms.lean)

The normalized observation is the low byte for readonly, isexplain and
frombind, the low two bytes for nochange, or `none` for a null statement.
`FieldQuery.result_sound` equates this observed prefix with the
corresponding little-endian prefix of the pinned four-byte snapshot.
It proves that the instruction shifts and masks, including the
complemented zero test for the two nochange flags, implement the
handwritten value queries with the generated layout. The public result
theorems compose each execution with that proof via `FieldQuery.correct`.
[Observation contracts](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Field/Defs.lean) · [Shared theorems](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Field/Thms.lean)

## Source and replay

The [value queries](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Defs.lean)
are handwritten. Replay extracts the selected return expressions and
function-body hashes from the digest-pinned amalgamation. Both compilers
check the pinned macro profiles and run [the C layout probe](layout.c).
The probe measures bitfield representations, member offsets and flag
constants and checks the field sizes, signedness and wide read bounds.
Its common result generates [the Lean layout constants](../../Silmaril/X86/SqliteGetters/Guarded/Stock35401/Layout.lean)
used by the contracts. This gives checked source and layout evidence for the
handwritten queries. The machine theorem relies on the repository's Open9
instruction semantics. A verified C frontend or compiler proof is outside
its scope.

Use the package versions and fresh matrix command in
[the fixture replay](../sqlite-pure-fixture/README.md), then run the strict
batch replay from the repository root with the pinned Lean toolchain.

```sh
python3 -B tools/sqlite-getters-batch-e/replay.py "$scratch/build" "$scratch/guarded"
```

Replay checks the complete final ELF hashes, symbol bindings and file extents,
the absence of relocation writes across each extent, and agreement between
GNU and LLVM objdump on every instruction boundary and byte. It compares the
fresh receipt and generated Lean inputs exactly, builds with warnings as
errors, checks theorem axioms, and replays the declarations with LeanChecker.
Negative probes reject modified bytes, substituted compiler profiles at
both the ELF and recipe gates, reduced object read budgets, a layout with
a widened `ynVar`, and a flag-selected subtype read extending outside
lower-canonical memory. For each normalized getter, Lean also checks that
a backed GCC span with missing four-byte backing meets the GCC execution
premise and fails both the Clang execution premise and the original
paired domain.
