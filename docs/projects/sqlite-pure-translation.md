# SQLite register-only translation certificates

The prototype turns an AMD64 function object into a candidate bitvector
program. The Lean checker independently decodes the object and checks each
instruction against the candidate. The accumulator and register checkers share
an instruction simulation that proves a first-return trace of `X86.Ext.step`
and the exact ABI state at return.
[IR and checker](../../Silmaril/X86/PureLeaf/Defs.lean) ·
[Runtime contract](../../Silmaril/X86/PureLeaf/Contract/Defs.lean) ·
[Theorems](../../Silmaril/X86/PureLeaf/Thms.lean)

## Function-object contract

The producer reads one function object as JSON. The following is a
standalone function object.

```json
{"base":4096,"entryOffset":0,"abi":"sysv64","relocationOffsets":[],"bytes":[184,1,0,0,0,195]}
```

- `base` is the link-time virtual address of the first byte, or a section
  offset for an ET_REL object with the section address supplied as the bias.
  `entryOffset` is
  relative to that base. The entire suffix from entry through the end of
  `bytes` is the function extent. Supply exactly that extent, including the
  return and excluding padding after it. All numbers are JSON integers.
- `abi` is `sysv64`. `relocationOffsets` is empty. Bytes are integers in
  0–255 in address order.
- Keep the artifact digest, symbol name, file offset and evidence of the
  executable span in the upstream record. When using a
  `Decompile.FunctionSpec`, slice its `[entry, entry + size)` interval from
  the enclosing `Decompile.Region`, then use `entry` as `base` and zero
  as `entryOffset`. The caller supplies the object bytes and metadata.

```sh
lake build --wfail +Silmaril.X86.PureLeaf.Thms
lake exe sqlite-pure-propose object.json
```

The getter above emits `{"first":["constant",1],"rest":[]}` in accumulator mode.
The initializer tags are `constant`, `addArg` and `zeroWithFlags`. The rest of the program
contains `["set", initializer]` and `["andMask", byte]` operations. Fixture
replay parses these constructors and width-checks the numeric fields
before rendering the typed Lean `Program`. The checker then validates
that program against the original object.

| Canonical input accepted by `Ext.decodeAll` | IR operation |
| --- | --- |
| `B8 id`, `mov eax, imm32` | Assign a 32-bit constant and preserve flags |
| `lea eax, [rdi+disp]` with no index | Add the displacement to low RDI modulo 2³² and preserve flags |
| `83 E0 ib`, `and eax, imm8` | Sign-extend the 8-bit mask to 32 bits and update logical flags |
| `31 C0` or `33 C0`, `xor eax, eax` | Assign zero and update logical flags |
| `C3`, near `ret` | End the program and pop the return slot |

The first operation initializes EAX from a constant, the first integer
argument, or XOR zeroing. Later operations may initialize again or mask EAX.
Every write zero-extends the 32-bit result into RAX. Logical operations use
the model's six arithmetic flags. CF and OF clear, AF is undefined, and SF,
ZF and PF come from the 32-bit result. The pure result depends only on low
RDI, and the strong contract preserves or computes the modeled flags.

Both checkers require a complete canonical decode and exactly one RET at the
end. They reject unsupported operand forms, including memory reads and
writes, branches, calls, stack adjustments and noncanonical encodings.
Both checkers reject missing or trailing instructions, out-of-range entry offsets, relocation
metadata and unsupported ABIs. The checker derives the permitted x86 forms
from each IR operation. The producer walks decoded instructions in the
opposite direction and supplies only a candidate. The checker theorem
depends on acceptance and the runtime premises. Accumulator mode also
requires the first assignment before masking and restricts writes to EAX.
Register-mode bodies inside the `-O0` frame-pointer prologue and epilogue
have a separate [standard-frame checker](x86-framed-leaf.md).
[Producer](../../tools/sqlite-pure-leaf/SqlitePurePropose.lean) ·
[Rejection tests](../../tools/sqlite-pure-leaf/Checks.lean)

### Register mode

`lake exe sqlite-pure-propose --registers object.json` emits a list of
typed operations as JSON arrays. Register fields use hardware GPR numbers
(EAX is 0, ECX is 1, EDX is 2, and ESI is 6). The replay driver checks
constructor tags, operand widths and register bounds before rendering Lean.

| Supported form | IR and modeled effect |
| --- | --- |
| `mov r32, imm32` | `move32` writes a 32-bit constant and preserves flags |
| `xor r32, r32` with identical operands | `zero32` writes zero and sets logical flags |
| `lea eax, [rdi+disp]` with no index | `leaArg` adds the displacement to low RDI and preserves flags |
| `and eax, imm8` | `andMask` uses a signed byte mask and sets logical flags |
| `cmp r32, imm8` | `cmpImm8` sets all modeled CMP flags using a sign-extended immediate |
| `cmovge r32, r32` | `selectGe32` uses SF and OF and preserves flags |
| `movabs rax, imm64` | `moveRax64` overwrites RAX and preserves flags |
| `cmp r64, r64` (opcode `39 /r`) | `cmpReg64` sets all modeled CMP flags |
| `setae al` | `setAeAl` writes 1 when CF is clear and 0 otherwise, preserving the upper 56 bits and flags |
| `movzx eax, al` | `zeroExtendAl` writes AL zero-extended through EAX to RAX and preserves flags |
| `ret` | Ends the program, including a body consisting solely of RET |

Destinations are typed EAX, ECX or EDX. A 32-bit write clears the upper
half, including when CMOV keeps the old low 32 bits. The checker requires a
live CMP for CMOVGE and SETAE. Move, LEA and select preserve the comparison.
XOR and AND invalidate it for the checker. The proof derives that all
conditions are defined after a live CMP. The
[SQLite Julian-day slice](sqlite-datetime-assembly.md) uses the added
register forms on a retained ET_REL symbol.

## Runtime premises and observation

`EntryMapped` requires initial RIP at `bias + base + entryOffset` and exact
executable bytes over the nonwrapping lower-canonical body. The placement
proof belongs to the caller. `CallReady` requires SysV stack alignment
(entry RSP modulo 16 is 8), a lower-canonical RSP and exit with room for
the pop, and a readable, backed little-endian eight-byte slot containing the
supplied exit address.

`check_sound` applies a local simulation lemma to each operation and then
executes the decoded RET. Every preceding instruction falls through with an
empty data access list, and the RET reads exactly the entry slot. The
`FirstReturn` witness counts the retirements before RET, including when the
popped address equals an address within the body. The final RIP is the
popped target and RSP advances by eight. The strong contract accounts for
each modeled register and flag. Register mode can write RAX, RCX and RDX.
Accumulator mode can write RAX. Memory, FS base and the other registers
are preserved except for the RET updates to RSP and RIP.
`RegisterCorrect.result` projects the strong contract to a finite return
with unchanged memory and an independently proved 32-bit result function.
`Correct.observational` provides the accumulator projection.

The judgment uses the repository's sequential Ext machine and its data
access lists. It assumes no interleaving or code changes during execution.
The model's hardware coverage, the incoming C signature, C equivalence,
and a proof that an OS loader established the mapping are outside this
judgment. The ABI tag identifies the convention stated at the interface.

## Pinned SQLite replay

```sh
python3 -I tools/sqlite-pure-leaf/check.py
python3 -I tools/sqlite-pure-leaf/check.py --clang /path/to/matrix/clang-O2/libsqlite3.so
```

Each command verifies the exact ELF SHA-256, copies the pinned function
slices to JSON, invokes the producer, checks the IR against the original
bytes via `decide +kernel`, and replays the reusable proof and the generated
fixture declarations using the existing LeanChecker driver. Use `--out` to
retain the function objects and Lean proofs. Clang uses the #5506 matrix
artifact and its reproduction instructions.
[#5506 replay guide](../../tools/sqlite-leaf-check/README.md)

| Function | Bytes | GCC file offset / VA | Clang file offset / VA |
| --- | --- | ---: | ---: |
| `sqlite3_libversion_number` | `b8 b1 99 2e 00 c3` | `0x13820` | `0x21b50` |
| `sqlite3_threadsafe` | `b8 01 00 00 00 c3` | `0x13830` | `0x21b60` |
| `sqlite3MemRoundup` | `8d 47 07 83 e0 f8 c3` | `0xff10` | `0xf8a80` |
| `sqlite3_global_recover` | `31 c0 c3` | `0xe2cd0` | `0x26ff0` |

The GCC ELF SHA-256 is
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.
The Clang ELF SHA-256 is
`9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37`.
The fixture script pins the selected symbols' sizes and file offsets using
their symbol records and the file-backed executable PT_LOAD with
`p_offset = p_vaddr`. Hashing and selection are host-side provenance
checks. For the three shared fixtures, #5506 separately proves ELF placement
and relocation facts. The additional function has the pinned host slice and
the same conditional Lean execution certificate.
[Fixture script](../../tools/sqlite-pure-leaf/check.py) ·
[#5506](https://github.com/hiloopai/silmaril-lean/pull/5506)

The calls and buffer memory accesses from the preceding SQLite work have
their own contracts. The call-graph exporter supplies artifact identity and
call evidence for the checked varint path.
[#5504](https://github.com/hiloopai/silmaril-lean/pull/5504) ·
[#5497](https://github.com/hiloopai/silmaril-lean/pull/5497) ·
[#5507](https://github.com/hiloopai/silmaril-lean/pull/5507)

### Signed timeout

The matched `-O2` fixture covers SQLite 3.50.4 and 3.54.1 with
`SQLITE_ENABLE_SETLK_TIMEOUT` and `SQLITE_ENABLE_API_ARMOR` absent. Its signed
i32 contract returns `SQLITE_RANGE` (25) for `ms < -1` and `SQLITE_OK` (0)
otherwise. The proof reads low RSI as the second SysV integer argument
and quantifies over all incoming register values and flags.
[Timeout contract](../../tools/sqlite-pure-leaf/Timeout.lean)

| Compiler | Body | 3.50.4 entry VA | 3.54.1 entry VA |
| --- | --- | ---: | ---: |
| GCC 14.2.0 | `cmp esi,-1; mov edx,0; mov eax,25; cmovge eax,edx; ret` | `0x53050` | `0x286a0` |
| Clang 19.1.7 | `xor ecx,ecx; cmp esi,-1; mov eax,25; cmovge eax,ecx; ret` | `0x22760` | `0x242e0` |

The body bytes differ across compilers and repeat across the two releases
within each compiler. The strong certificates retain the final CMP flags
and the distinct scratch-register effects. The projected theorems give
the same timeout result and unchanged memory for all four objects.
The pins record each full ELF and body digest, symbol-table index, virtual
address, file offset, size and macro dump digest from the matched builds.
[Timeout pins](../../tools/sqlite-pure-leaf/timeout-pins.json) ·
[#5510 build and symbol fixture](https://github.com/hiloopai/silmaril-lean/tree/eb2bdd32721c2aa9e96e0245ab3a934c438da2ed/tools/sqlite-pure-fixture)

Run the #5510 fixture on its pinned Debian x86-64 toolchain, then pass
the build directory and optionally the generated symbol census to the checker.

```sh
scratch=$(mktemp -d)
git fetch origin eb2bdd32721c2aa9e96e0245ab3a934c438da2ed a29561a4a16ee37a98e569412a4b8ede52e47793
git worktree add --detach "$scratch/fixture" eb2bdd32721c2aa9e96e0245ab3a934c438da2ed
python3 -B "$scratch/fixture/tools/sqlite-pure-fixture/replay.py" --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/census"
python3 -I tools/sqlite-pure-leaf/check.py \
  --clang "$scratch/build/3.54.1/clang-O2/libsqlite3.so" \
  --matrix "$scratch/build" --census "$scratch/census" --out "$scratch/proofs"
```

The optional census covers the fixture's category A symbol rows. It
rechecks exact artifact and body digests, caches candidate generation by
body bytes and kernel-replays a strong theorem for each accepted row at
its pinned virtual address. The four matched timeout objects also get the
high-level value contract. ELF provenance and initial memory mapping retain
the same boundary as the accumulator replay.

The pinned census attempted 363 rows and replayed 311 distinct ELF symbol
extents. Those extents contain 12 distinct bodies and 299 byte-identical
reuses. All 245 stock rows passed. The diagnostic builds accounted for the
52 rejections. The most common first blockers were `mov eax,edi`,
`mov rax,rdi`, immediate IMUL and TEST. Other first blockers included
BSR, SETA, MOVZX, 64-bit LEA and MOVABS. The row-level
`census-summary.json` records the exact forms and whether the canonical
decoder or the producer rejected them.

### Acyclic CFG mode

`sqlite-pure-propose --cfg object.json` proposes an instruction-sized CFG in
physical byte order. The JSON nodes have the form
`[offset, length, rank, flags, action]`. Offsets start at the symbol entry.
The CFG input uses the exact symbol extent with entry offset zero, an empty
relocation list, and the SysV64 tag. Register actions use the register-mode
encoding above, plus `copy32`, `move64` and `cmp64Imm8`. The additional
actions are `["bitTest64", bits, index]`, `["branch", condition, target]`,
`["jump", target]`, and `["ret"]`. Branch condition numbers are the x86
condition codes. Flags 0, 1 and 2 certify no defined flags, defined carry,
or defined comparison conditions, respectively.

Lean checks a positive-length partition of the whole body and decodes each
instruction from its own slice. It checks both the fallthrough and the signed
rel8 destination against the boundary table, decreasing rank on every edge,
and sufficient defined flags on every incoming edge. Rank can decrease on
an edge to an earlier byte offset. The supported control transfers are
short direct jumps, conditional short jumps and plain near returns. Register
BT supplies CF alone. The checker shares the register-operation simulation
with the straight-line checker.

The resulting `CFG.Correct` theorem runs the pure IR and simulates the same
path on `Open9.step` through the first RET. It accounts for all flags and
scratch writes, preserves FS base and every GPR outside RAX/RCX/RDX before
RET, and reports no body data accesses. The sole data access is the entry
stack-slot read by RET. As in straight-line mode, `EntryMapped` supplies
executable placement and initial RIP, and `CallReady` supplies the readable
SysV return slot. The projected i32 value theorem retains those trace and
frame guarantees.
[CFG definitions](../../Silmaril/X86/PureLeaf/CFG/Defs.lean) ·
[Soundness theorem](../../Silmaril/X86/PureLeaf/CFG/Thms.lean)

The actual target is SQLite 3.54.1's local Clang
`sqliteErrorFromPosixError` specialization for `SQLITE_IOERR_LOCK`.
The matched `-O2` symbol spans `[0x2d4f0, 0x2d524)` (static symbol 349).
DWARF locates the first argument in RDI and records the second as the
constant 3850. The direct call at `0x2b927` passes errno in EDI and maps
to source line 42715, where the second C argument is `SQLITE_IOERR_LOCK`. The diagnostic Clang build has the same 52 bytes
at `[0x20830, 0x20864)` (symbol 566). The JE at body offset 44 goes back to
the RET at offset 28. Both entries project the same result over **all**
EDI bit patterns, including negative i32 values. Errnos 4, 11, 13, 16, 37
and 110 return 5, errno 1 returns 3, and all others return 3850.
[Source specialization context](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L42715) ·
[Value proof](../../tools/sqlite-pure-leaf/PosixError.lean)

The same `--matrix` and `--census` command above replays these objects as
well as the straight-line objects. **Artifact binding** is the host-side
#5510 ELF hash, static symbol, executable file slice and dynamic relocation
evidence. The 52-byte body SHA-256 is
`659528a6f76d458237deb96181173018c0fae948a10a38c4fe36d8f438d1ecd3`.
**Body checking** is the independent Lean decoder and kernel replay on the
extracted bytes and proposed CFG, conditional on runtime mapping and the
return slot. The generated `CfgCensusFixtures.lean` contains the two
exact-byte instances. The format and symbol checks establish link-time file provenance.

The acyclic census attempts 19 #5510 category B rows across 13 distinct
bodies, excluding four separately identified loop rows. Two extents replay
with one distinct body. `cfg-census-summary.json` lists per-row certificates
and first blockers. GCC's acyclic `sqlite3LogEstToInt` starts with a
halfword sign extension and also needs partial-register SAR, immediate IMUL,
ADC and variable shifts. The diagnostic GCC errno clone needs TEST and a
different CMOV condition. The checker adds the MOV forms shared with the
Clang specialization and leaves those additional forms outside this slice.
