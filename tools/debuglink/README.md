# A compiled x86-64 addition in Lean

[`Silmaril.X86.Debuglink.addNumbers`](../../Silmaril/Machine/X86/Debuglink/Thms.lean)
proves a successful call for every pair of 32-bit arguments. It uses the
[24 executable bytes](../../Silmaril/Machine/X86/Debuglink/Defs.lean) of
`addNumbers` in the stripped pyelftools `debuglink` fixture.

## Replay

From the repository root, use Python 3 and the pinned [Lean](../../lean-toolchain)
and [Lake dependencies](../../lake-manifest.json).

```sh
python3 -B -m tools.debuglink.check
```

The [driver](check.py) builds the theorem with `--wfail`, runs
[Check.lean](Check.lean) and rechecks the whole import closure with
`leanchecker --fresh`. The audit includes private imports, rejects dependencies
on the lifts and oracles, and checks the transitive axioms of all five public
theorems against `propext`, `Classical.choice` and `Quot.sound`.

The `#guard` regressions run the native model separately from the proof.
They use link 0x118a, the address after the fixture's CALL at 0x1185, and
cover 7 + 3, unsigned wrap with nonzero upper halves and the signed
overflow boundary. Changing ADD to SUB at offset 20 breaks
the byte match and returns `0xfffffffc` for (7, 3). Removing the RET byte
gives a fetch fault. Removing a caller-slot byte gives a RET data fault.

## Bind the proof to a local ELF

The [upstream fixture](https://github.com/eliben/pyelftools/blob/22fc17c7635b761b1a36940b7ae3cd82ef9484b3/test/testfiles_for_unittests/debuglink)
is pinned in [the replay manifest](../sleigh_vex/replay.py).
The name comes from the [C example](https://github.com/eliben/pyelftools/blob/22fc17c7635b761b1a36940b7ae3cd82ef9484b3/test/testfiles_for_unittests/debuglink.c).
Pyelftools publishes a [public domain dedication](https://github.com/eliben/pyelftools/blob/22fc17c7635b761b1a36940b7ae3cd82ef9484b3/LICENSE).
Only the function bytes are included here.

| Object | Bytes | SHA-256 |
| --- | ---: | --- |
| ELF64, little-endian, x86-64, ET_DYN | 14576 | `a6cd7e4b92c9a3db629a3a5203a58a42d001462d67a63e8105b00d6aaac08e3e` |
| Link-time VA [0x1149, 0x1161) | 24 | `d17e5b36f65ac84daf9f7bcb43bde4aeef222c3d28f4cd8c075c655005aeacde` |

With [pyelftools 0.33](../sleigh_vex/requirements.txt) installed, add
`--elf path/to/debuglink` to the replay command to check a local file offline.
These commands download the fixture to a temporary directory and run that check.

```sh
tmp=$(mktemp -d)
python3 -m venv "$tmp/venv"
"$tmp/venv/bin/pip" install --only-binary=:all: pyelftools==0.33
rev=22fc17c7635b761b1a36940b7ae3cd82ef9484b3
curl -fsSL "https://raw.githubusercontent.com/eliben/pyelftools/$rev/test/testfiles_for_unittests/debuglink" -o "$tmp/debuglink"
"$tmp/venv/bin/python" -B -m tools.debuglink.check --elf "$tmp/debuglink"
```

The driver checks the full length and SHA-256 before the
[ELF selector](../sleigh_vex/region.py) resolves the span on the same
immutable snapshot. The unique covering PT_LOAD is RX with
`p_offset = p_vaddr = 0x1000` and `p_filesz = p_memsz = 0x1c1`.
The file offset is `p_offset + (0x1149 - p_vaddr) = 0x1149`.
Lean checks the extracted list equals `Debuglink.bytes` by reflexivity and
applies `addNumbers` with **that list** in the load premise. This command
never executes the ELF. Python, SHA-256, ELF parsing and selection are trusted
for provenance. The kernel proves the contract independently of these tools.

## Contract

The [entry conditions and postcondition](../../Silmaril/Machine/X86/Debuglink/Defs.lean)
use one [process memory](../../Silmaril/Process/Memory.lean) for code and data.
Write `S` for incoming RSP.

- All 24 bytes are executable and backed at the incoming RIP, at any address
  where the span fits. Applying the result to a relocated ELF assumes the
  loader installed these exact bytes at load bias + 0x1149.
- `16 ≤ S` and `S + 8 < 2^64`. The scratch interval `[S − 16, S)` is readable,
  writable and disjoint from the code. Stores install backing before any
  scratch load. The readable, backed word at `[S, S + 8)` contains the link
  in little-endian order.
- There is no alignment test in this model. Ordinary System V AMD64 entry
  has `S mod 16 = 8` and space below RSP in the red zone.
  [`caller_valid`](../../Silmaril/Proofs/Machine/X86/Debuglink/Caller.lean)
  provides an aligned example for every pair of full register words and every
  link. The general theorem leaves other registers, flags and FS base arbitrary.

The [proof](../../Silmaril/Proofs/Machine/X86/Debuglink/Execution.lean) uses
the existing [Ext machine](../../Silmaril/X86/Ext/Machine.lean).
It proves each decode on the consumed slice, re-establishes the loaded image
in the current memory and checks the executor. Nine instructions retire.
The tenth returns to the entry slot's value. `returns` gives uniqueness.

| Byte offsets | Instructions | Ordered data accesses |
| --- | --- | --- |
| 0, 4, 5 | ENDBR64, PUSH RBP, MOV RBP,RSP | Store 8 at S − 8 |
| 8, 11 | Spill EDI, ESI | Store 4 at S − 12, then 4 at S − 16 |
| 14, 17 | Reload EDX, EAX | Load 4 at S − 12, then 4 at S − 16 |
| 20, 22, 23 | ADD EAX,EDX, POP RBP, RET | Load 8 at S − 8, then 8 at S |

`Post.sum_mod` gives the unsigned RAX value `(EDI + ESI) mod 2^32`.
RDX holds zero-extended EDI. RSP is `S + 8`. All other general registers,
including RBP, RBX and R12–R15, retain their entry values, as does FS base.
The six modeled status flags are those of 32-bit ADD with operands ESI, EDI.

`Post.trace` records [accesses](../../Silmaril/X86/MemEvent/Defs.lean) for
each fetched instruction, including unchanged-value stores. `writes_exact`
identifies their write set with scratch. Independently, `Post.prefixes` and
`Post.frame` show that mappings and every byte or hole outside scratch are
unchanged at every instruction boundary. Code and the caller slot survive.

## Scope

Ghidra and VEX suggested the contract. Neither translation is a premise.
The result concerns compiled bytes in Silmaril's handwritten sequential
user-mode model. ENDBR64 decodes and advances RIP by four. CET enforcement,
shadow stacks, canonical-address checks, paging, concurrent modification and
interrupts are outside the model. The theorem excludes modeled faults during
the ten steps and ends before fetching at the link. It does not verify the
caller, whole ELF, loader, Python, source-level signed overflow, IR equivalence
or correspondence with a physical CPU.
