# SQLite build-query answers

The [build-query problems](../../corpus/sqlite/equivalence/build-queries/README.md)
compare `sqlite3_libversion_number` and `sqlite3_threadsafe` across seven pairs
of pinned SQLite shared objects. Each problem asks for both functions' bytes in
their ELF files and for both placements to implement the same `int` constant at
the System V boundary on `Open.isa`. `Equivalence.Answers.Thms` answers all
seven with `@[solves]`.
[Problems](../../Silmaril/Elf/Corpus/SqliteBuildQueries/Equivalence/Defs.lean) ·
[Answers](../../Silmaril/Elf/Corpus/SqliteBuildQueries/Equivalence/Answers/Thms.lean)

| Problem | Left | Right | Constant |
| --- | --- | --- | ---: |
| `versionOptimization` | 3.54.1 default `-O0` | 3.54.1 default `-O2` | 3054001 |
| `threadsafeOptimization` | 3.54.1 default `-O0` | 3.54.1 default `-O2` | 1 |
| `versionStripping` | default `-O2` unstripped | default `-O2` stripped | 3054001 |
| `threadsafeStripping` | default `-O2` unstripped | default `-O2` stripped | 1 |
| `versionConfiguration` | default `-O2` | small `-O2` | 3054001 |
| `smallThreadsafeOptimization` | small `-O0` | small `-O2` | 0 |
| `threadsafeRelease` | 3.50.4 default `-O0` | 3.54.1 default `-O2` | 1 |

## Proof

The `CodeAt` facts were already in `Equivalence.Thms`. Two lemmas prove the
`SysV.Implements` obligations for an instruction `i` that leaves the constant in
EAX and changes no other general register, such as `mov eax, imm32` or
`xor eax, eax`:

- `flat_implements`: `i; ret` with a zero-byte frame, the `-O2` bodies;
- `framed_implements`: `push rbp; mov rbp, rsp; i; pop rbp; ret` with the
  eight-byte frame of the saved RBP, the `-O0` bodies.

From every System V call entry, the open machine reaches the first return with
the constant in EAX and RSP past the return word. The callee-saved registers
are restored, and memory changes only in the frame. Each `X86.Ext` step is an
open step. Every earlier state has its stack pointer at or eight bytes below the
entry's, so it is not a returned state, whatever the return address is. Each of
the ten placements applies one lemma, and the kernel checks its decodes.
[Lemmas](../../Silmaril/Proofs/Elf/Corpus/SqliteBuildQueries/Equivalence/Leaves.lean)

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.Answers.Thms
```

The answers use only `propext`, `Classical.choice` and `Quot.sound`.

## Contextual problems

`Context.Thms` answers `silmaril.corpus.sqlite.libversion_number.contextual`
and `silmaril.corpus.sqlite.threadsafe.contextual`. Each relates the actual C
function to its `-O2` body in the canonical 3.54.1 shared object,
`mov eax, imm32; ret`. The source projection, the code bytes and the run of
the actual elaboration were already proved. The answers add:

- `elaborates`: the C function elaborates to the selected Core procedure, and
  the elaborated file records its function information under the procedure's
  own symbol;
- the Core run from `Context.prepare` is forced. `cbv` runs it to
  `Defined(Specified n)`, which makes the entry safe (`safe_of_forced`), and
  checks that after 72 steps it reaches a final state with `n` and the entry's
  allocations, bytes, dead objects and output;
- `flat_implements` gives every System V call one first return, the open
  machine being deterministic, with `n` in EAX, the ABI restored and memory
  unchanged.

`obligation` combines them: both sides observe the same `int`, and the source
leaves the observed memory unchanged.
[Proofs](../../Silmaril/Proofs/Elf/Corpus/SqliteBuildQueries/Context/Answers.lean) ·
[Answers](../../Silmaril/Elf/Corpus/SqliteBuildQueries/Context/Thms.lean)

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteBuildQueries.Context.Thms
```

These answers also use only `propext`, `Classical.choice` and `Quot.sound`.

## Global-pointer problem

`SqliteGlobalVersion.Context.Thms` answers
`silmaril.corpus.sqlite.libversion.global-pointer.contextual`. The C function
returns `sqlite3_version`, and its `-O2` body,
`mov rax, [rip + 0xfb7b1]; ret`, returns the resolved GOT slot. The source
entry runs the actual global initializer with the default stepper, and the
context holds an arbitrary 64-byte caller payload apart from both.

- `run_of_forced`: when every state has one successor, `run` ends where the
  forced run ends. One `cbv` evaluation then decides the initializer and the
  getter for an arbitrary payload. The initializer returns the pointer to
  object 1 at `globalAddress`, and the getter is safe and returns that pointer
  after 29 steps, leaving the memory unchanged but for the current location.
- `returns`: every System V call reaches one first return with
  `globalAddress` in RAX, the ABI restored and memory unchanged.
- `witness`: one region maps every address, and the return word, the code,
  the GOT slot, the version bytes and the payload are installed at disjoint
  addresses. It gives every payload a joint entry.

The `cbv` evaluation of the two runs takes about ten minutes.
[Proofs](../../Silmaril/Proofs/Elf/Corpus/SqliteGlobalVersion/Context/Answers.lean) ·
[Answer](../../Silmaril/Elf/Corpus/SqliteGlobalVersion/Context/Thms.lean)

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.Thms
```

This answer also uses only `propext`, `Classical.choice` and `Quot.sound`.

## Scope

The machine facts are about the handwritten `X86.Ext` model under `Open.isa`,
not about hardware, and the source facts about this library's Cerberus Core
semantics. They cover only these bodies, and as the global-pointer problem
states, nothing about the dynamic loader or whole-program startup.

The formal-function catalog in
`corpus/measurements/formal-functions/checks.json` pins the problem modules,
the build-query READMEs and the semantic inputs. They still describe all ten
problems as unproved, and the corpus and explorer tools accept only that
catalog status. Recording the answers there needs a reviewed catalog update.
