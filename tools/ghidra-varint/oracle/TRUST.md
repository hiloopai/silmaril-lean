# Soundness boundary for the length fixture

The reference is the [REMS Sail x86 snapshot][model] at
`0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf` with Harvard byte access.
The translation instance is the [Ghidra snapshot][ghidra] of the same
[33 bytes](../length.hex). Each side starts at its own execution entry point.
The SQLite source and its specification play no part in the Sail extraction.
The [upstream model licence](LICENSE-model) gives the authors and terms.

## Untrusted proposals and the kernel checks

[Binding.lean][binding] pins all 33 bytes independently of both generators.
`invoke` compares the supplied image to this literal and to the proposal.
`Certificate` requires equality to the literal and checks every consecutive
fetch slice at its incoming PC against explicit bytes. These slices include
the entire decoded instructions, both short-branch footprints, NOP
displacements and unreachable padding. There is no unaccounted lookahead
in these rows. The untaken branches omit their displacement from the
accessed slice. Their other variant and the full image still bind that byte.

The remaining obligations compare the **entire** projected row on all
specialized inputs. This includes fetch count, undefined-choice count,
continuation versus return, the ordered stack addresses, and all five
outgoing fields, even for arbitrary return-continuation arguments.
Outside the listed domains the table must return `none`.
`certified` proves the obligations about the generated table.
`certificate_unique` proves that any certified proposal has exactly the
same bytes and row function. The execution proof uses the certificate's
field equalities at each step. A proposer can supply a proof, which the
kernel checks. No equality oracle for functions is used.

[Packets.lean][packets] separately freezes the complete p-code expressions,
PCs and lengths of the reviewed candidate. `Accepts` is decidable.
The kernel checks equality of the image and packet list and that the
concatenated marker slices cover the image exactly. `candidate_sound`
uses the checked packet equality and the interpreter theorem.
`sound` instantiates it with the positive proof `accepted`.
Neither generator writes the independent pins. Editing a candidate and
updating its file hashes cannot discharge these proof obligations.
Changing a pin changes the reviewed proposition.

The validator checks artifact consistency and the complete projected
contract. It does not certify the Sail-to-table translation. The link
between the literal and the bytes in the external file is checked by
regeneration and hashes. Lean does not read the file or verify either
generator's reported provenance.

## External obligation

The trusted boundary is **one projected Sail step** on the specialization
domains below. For each retained input, the specialization must cover every
allowed choice, terminate without fault, preserve the fixed controls and data,
and correctly record the fetched extent, data addresses, return event and
projected register values. The step table has to be reproducible from the
pinned model and bytes. No function result, branch destination, return value
or successful execution is a Lean hypothesis. The kernel checks composition
and coverage of the specialized domains starting with arbitrary input words.
It checks the extracted machine, without a formal semantics of the Sail
compiler or a proof that specialization preserves semantics.

This obligation relies on the following components.

1. The archived Sail model defines the reference. Its manual support code,
   ACL2 translation decisions and any errors in this snapshot are accepted
   as part of that reference. There is no claim of equivalence to ACL2, a
   vendor manual or hardware.
2. [build.sh](build.sh) adapts the final byte read in [rb][rb]. It retains
   the upstream read log at that byte boundary. The
   Sail frontend, standard library, bundled Z3 type checks and unoptimized C
   backend must preserve the reached Sail semantics, including exceptional
   control flow. [Hashes](generated.sha256) identify the complete generated
   input to specialization. No SMT result discharges a length or equivalence
   theorem. There is no use of the Sail Lean backend's choice defaults.
3. [specialize.py](specialize.py) interprets the reached fragment of that
   C output. The trusted code includes function and enum discovery, macro
   normalization, pycparser, jumps and local variable handling, value copies,
   out-parameters and the listed Sail runtime primitives. It uses mathematical
   integers for Sail integers, checked conversions for machine integers,
   fixed widths for bitvectors and little-endian bit indices. Records have
   value semantics. It relies on the compiler's generated naming, allocation
   and use of initialized values, exact integer conversions and lack of C
   overflow or aliasing that changes results. It does not implement general
   C. Unrecognized reached operations, unresolved control, invalid accesses,
   assertions that fail, profile writes and model faults abort extraction.
4. [extract.py](extract.py) supplies fixed controls, the two byte maps and
   independent symbolic input bits. It drives the upstream
   [fetch/decode/execute function][step], including prefixes, ModR/M, SIB,
   operand selection and register writes. A return row requires the
   [RET body][ret] to run to completion, fetch C3 and read exactly addresses
   8 through 15. The continuation is generated from the outgoing wires.
   Contiguous suffixes of unsigned words render as division by powers of
   two. The only residual comparison is a zero test with verified literal
   branch assignments. All other exported words must be constants or exact
   input suffixes. The wiring, case combination and Lean printer are trusted.
5. The parent [regenerator](../regenerate.py), pypcode and SLEIGH files
   supply a candidate and its external provenance. Functional agreement
   is kernel checked for the candidate and requires no assumption of
   SLEIGH accuracy. The [p-code interpreter][pcode]
   defines the target. The proof compares these two specific artifacts.
   GCC and objcopy can reproduce the fixture separately. No compiler
   correctness theorem or general Ghidra correctness theorem is assumed.

Checksums, the host, archive tools, Python and the relevant runtime
implementations are trusted for reproduction. The native cross-check also
uses GCC, the linker and Sail's C/GMP runtime. Native traces can expose
disagreement but cannot establish universal correctness. The two replays
share the generated C and could share a compiler error.

## Execution profile

- Sequential, uninterrupted execution at RIP 0 in the model's 64-bit
  application view. Status and fault are clear and register logging is off.
  The profile uses MSR 0 equal to 1024 (EFER.LMA), hidden CS attributes
  equal to 512 (CS.L), CR0 equal to zero and visible CS selector zero.
  These select [64-bit mode][mode] and disable alignment checking. They
  describe a model configuration, without asserting processor mode
  consistency or a bootable hardware state. Unlisted register reads fail
  specialization. All 32 incoming model flag bits are covered, including
  patterns outside the hardware ABI.
- Sail's model uses 48-bit canonical linear addresses and, in application
  view, skips page translation. It does not establish page permissions,
  physical mappings, segment setup or an OS calling environment. The
  upstream [feature predicates][features] accept features by default.
  [Memory helpers][memory] include an incomplete base-register selector
  and a limited access check. Unimplemented opcodes, interrupts,
  concurrency, asynchronous errors and other modes are outside the result.
- The code image is immutable throughout. Data is a separate, potentially
  mutable byte map. There is no self-modification, aliasing between maps,
  device memory, or external change to data during the call. This path
  performs no stores. Only data bytes 8 through 15 need to exist. The
  adapter rejects missing bytes instead of using the C runtime's defaults.
- Entry RDI and RAX range over all 64-bit words. RSP is exactly 8, satisfying
  the SysV entry congruence. Its post-pop value 16 is canonical. The
  little-endian slot value is below 2^47. This deliberately excludes the
  high canonical half. There is no requirement that the destination be
  executable, distinct from the image or even distinct from the current
  instruction. Execution stops **after** the pop and RIP write. Relocation,
  general RSP values and an entire SysV calling convention are outside scope.
- The model can stutter when status or fault is set. The driver rejects those
  states before and after every step. The extracted table admits only healthy
  steps. A missing row, invalid linkage or exhausted budget in Lean is a
  profile failure, with no promise to reproduce Sail exception text or
  intermediate fault state.

## Read logging

Adapter revision 2 keeps the unconditional [memory-read log][log] normally
emitted by `memi`. It passes the returned byte and the original 52-bit
address. The model labels both kinds of access “R” in the printed log.
Map selection uses the original tag before that information is lost.
Native replay checks each line's RIP, address, size and byte against
the fetch or data map. Symbolic replay executes the same logging body,
retaining symbolic bitvectors as formatting tokens. It checks one record
per read in order and checks that the call changes no register or choice
count and performs no further reads. The output sink returns unit.

Erasing this log assumes total formatting and output without exceptions,
blocking, resource failure, changes to machine state or feedback from
the environment. The comparison excludes the extra events and their
formatted representation. No confidentiality or equivalence of I/O
traces follows from the function theorem.

## Coverage and choices

The extractor is given candidate starting offsets, never successor offsets.
At 11 and padding offset 26 it specializes RAX to 1. At 16 it separately
executes RAX values 1 through 9. Everywhere else RAX is symbolic. RDI is
always symbolic and the return slot is formed from a symbolic 47-bit address.
The remaining data can be arbitrary because each read is checked and the
extractor has no store primitive. Both incoming ZF values are tried for
each case. The [table][table] retains the untaken [short jump][jump]'s
single fetch and the [SIB NOP][nop]'s displacement fetch. The kernel proof
shows the loop stays in range and that padding at 26 is unnecessary.

[SHR][shr] defines ZF but leaves AF and OF undefined at this count.
[write_user_rflags][flags] obtains choices via `undef_flg`. C instantiates
`undefined_nat` with zero. Symbolic replay instead introduces a fresh
unconstrained bit for each low-bit projection of that natural. Other uses
of the undefined natural are unsupported. It checks that the two wires
land in AF and OF and that neither escapes into a row. Incoming non-ZF
flags are independently unconstrained on every step, so the next step
also covers every possible outgoing pattern.

For the recursive parity helper, replay first runs the generated
`logcount_int` on all 256 byte inputs in isolation. At a symbolic call
it checks the input width, allows at most one such call per step, tries
every result of the finite enumeration and requires identical projected
rows. This may forget a correlation in PF. The projection is independent
of that correlation. Unknown bits are never silently set to zero. Coverage
of all choices is an **external specialization check**. Lean consumes the
deterministic projection. Full flag equality fails on a concrete example.
Start with RDI and RAX zero and OF set (RFLAGS 0x802). Both return 1.
The p-code preserves OF at 1 and the native Sail C run ends with OF 0.
[Checks.lean][checks] and [test_run.py](test_run.py) exercise both sides.
This is one permitted choice of the undefined flag.

## Kernel and observation

[Run.lean][proof] reduces the generated rows and bounds the loop by the
remaining base-128 digits. [Thms.lean][thms] combines the result with the
independent p-code theorem. The checked observation is unsigned EAX and the
unchanged data map. Source retirement additionally gives full RAX, RDI,
ZF, RSP and RIP. The target abstracts its RET sequence. There is no claim
of equal memory traces, all-register or flag equality, timing, or execution
of caller code.

`sound` proves totality on the profile. In `same_behaviors`, source-to-target
inclusion means coverage and target-to-source inclusion means refinement.
Both hold because the observed sets at fixed input are singletons.
`translation_mono` compares input domains. Fuel stability concerns successful
execution with more steps. Numerical monotonicity concerns the common count.
None of these statements quantifies over arbitrary edits or other programs.

The [checks][checks] allow only `propext`, `Classical.choice` and `Quot.sound`.
Fresh replay trusts the pinned Lean kernel and checker. Replaying Lean alone
cannot validate the two external artifact generators.

[ghidra]: ../../../Silmaril/Machine/Ghidra/Varint/Fixture.lean
[pcode]: ../../../Silmaril/Machine/Ghidra/Varint/PCode.lean
[table]: ../../../Silmaril/Machine/Ghidra/Oracle/Snapshot.lean
[proof]: ../../../Silmaril/Machine/Ghidra/Oracle/Run.lean
[thms]: ../../../Silmaril/Machine/Ghidra/Oracle/Thms.lean
[checks]: ../../../Silmaril/Machine/Ghidra/Oracle/Checks.lean
[model]: https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model
[rb]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L676
[step]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L2416
[ret]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/subroutine.sail#L77
[mode]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/modes.sail#L31
[features]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L45
[memory]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/memory_accessors.sail#L20
[jump]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/conditional.sail#L42
[nop]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/exchange.sail#L88
[shr]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/shifts_spec.sail#L329
[flags]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L550
[binding]: ../../../Silmaril/Machine/Ghidra/Oracle/Binding.lean
[packets]: ../../../Silmaril/Machine/Ghidra/Oracle/Packets.lean
[log]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/logging.sail#L57
