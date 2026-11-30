# SQLite register-only translation certificates

The prototype turns an AMD64 function object into a candidate bitvector
program. The Lean checker independently decodes the object and checks each
instruction against the candidate. One soundness theorem connects acceptance
to a first-return trace of `X86.Ext.step` and to the exact ABI state at return.
[IR and checker](../../Silmaril/X86/PureLeaf/Defs.lean) ·
[Runtime contract](../../Silmaril/X86/PureLeaf/Contract/Defs.lean) ·
[Theorems](../../Silmaril/X86/PureLeaf/Thms.lean)

## Function-object contract

The producer reads one function object as JSON. The following is a
standalone function object.

```json
{"base":4096,"entryOffset":0,"abi":"sysv64","relocationOffsets":[],"bytes":[184,1,0,0,0,195]}
```

- `base` is the link-time virtual address of the first byte. `entryOffset` is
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

The getter above emits `{"first":["constant",1],"rest":[]}`. The initializer
tags are `constant`, `addArg` and `zeroWithFlags`. The rest of the program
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

The checker requires a complete canonical decode and exactly one RET at the
end. It rejects unsupported operand forms, including memory reads and
writes, branches, calls, stack adjustments, other destination registers and
noncanonical encodings. It also rejects missing or trailing instructions,
an AND before the first assignment, out-of-range entry offsets, relocation
metadata and unsupported ABIs. The checker derives the permitted x86 forms
from each IR operation. The producer walks decoded instructions in the
opposite direction and supplies only a candidate. The checker theorem
depends on acceptance and the runtime premises.
[Producer](../../tools/sqlite-pure-leaf/SqlitePurePropose.lean) ·
[Rejection tests](../../tools/sqlite-pure-leaf/Checks.lean)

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
popped target, RSP advances by eight, and only RAX, RSP, RIP and the six
modeled flags can change. Memory, FS base and every other general-purpose
register are preserved. `Correct.observational` projects this to a finite
return yielding the pure 32-bit result with unchanged memory.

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
call evidence for the checked varint path. Here the fixture scope is four fixed, relocation-free function objects.
[#5504](https://github.com/hiloopai/silmaril-lean/pull/5504) ·
[#5497](https://github.com/hiloopai/silmaril-lean/pull/5497) ·
[#5507](https://github.com/hiloopai/silmaril-lean/pull/5507)
