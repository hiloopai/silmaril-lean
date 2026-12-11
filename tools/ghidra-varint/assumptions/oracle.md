# The Sail x86 oracle

The reference is the plain [REMS model snapshot][rems] at
`0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf`, in 64-bit application view
with the Harvard memory interpretation below. The [inventory](coverage.md)
covers the two fixed SQLite images. This page records source facts and
obligations. See the [scoped results by revision](README.md#oracle-and-observation-results-on-separate-revisions)
for discharged obligations and external trust. **No equivalence with this oracle is proved by
the inventory or by generating Lean.**

## Origin and limits of the oracle

- REMS translated part of the ACL2 **x86isa** books and combined it with
  handwritten support. The [instructions][rems] cite the ACL2 8.5 manual.
  The [translator configuration][cfg] points to a local `x86.lisp`, a saved
  ACL2 process and patches, and selects the logic branch of `mbe`.
  It does not pin the books or prove which local configuration produced
  this snapshot. ACL2 [8.5][acl2] is a comparison source here.
- [Filters and type overrides][filters], [special forms][forms],
  [manual opcode and error rewrites][manual] and [patched functions][patches]
  matter. Examples include dropping the prefix error flag, approximating
  errors in stack/subroutine code, and replacing operand access and shifts.
  The [prelude][ints] represents signed quantities as bitvectors, implements
  slicing, extension, truncation and [ACL2 arithmetic shift][ash], and
  asserts range conditions. Take the resulting definitions as the oracle.
  No preservation of ACL2 guards, errors, state or arithmetic is inferred.
- The [feature predicates][features] always report enabled. ACL2 has a
  [constrained CPUID function and default attachment][cpuid]. The image
  executes no CPUID. This model has no check against the host’s feature set.
  The [mode selector and extension hooks][hooks] choose compatibility when
  the long-mode predicate is false and decline extra prefixes and opcodes.
  Use the stock [Makefile file order][build] without extension or test
  splices. Other modes, missing opcodes, privileged execution, interrupts,
  device effects, concurrent agents and microarchitectural behavior are
  outside this contract.
- Relative soundness accepts these Sail sources and fixes their external
  effects. Trust in ACL2-to-Sail fidelity, the compiler that built SQLite,
  an operating system or hardware would be additional claims. An unchecked
  Sail-to-Lean translation also remains a trust boundary even if the
  generated definitions and all downstream proofs pass kernel replay.

## Entry, progress and return

| Source fact | Restriction or obligation |
|---|---|
| [Initialization][init] does nothing. [Configuration][config] truncates fields. [`set64bit`][mode] ignores its argument and sets EFER.LMA and CS.L, exactly the [mode predicate][modep]. | Set those bits, `app_view = true`, `ms_reg = fault_reg = false`. Initialize every register that can be read, including control and segment fields, flags, register-logging state, and scratch GPRs. Fix logging off or prove it observationally inert. Specify every additional reset restriction. The program supplies neither a boot state nor a caller. |
| [Register bank][regs] uses [64-bit values][regtype], 32-bit RFLAGS, a [48-bit RIP view][rip] with sign extension on write, and checked GPR indices. | Start at the chosen base plus an entry offset. Relate actual argument registers, memory and RSP to the raw call. Initially zero raw scratch fields do not prove independence from incoming machine state. Construct a legal entry for each admitted input. |
| [`x86_fetch_decode_execute`][step] returns immediately when `ms()` or `fault()` holds. [Faults and model errors][errors] throw `Emsg`. Range assertions and platform errors can also prevent a step. | Establish nonempty progress and successful retirement for **every** allowed choice up to return. Reject stutters due to error flags, exceptions, unsupported operations, stuck evaluation and exhaustion. Exclude asynchronous changes to the machine. |
| [`x86_run_halt`][halt] tests a halt address before stepping, catches `Emsg`, and can return a count on error or budget exhaustion. | A matching RIP, step count or process exit code alone is insufficient. Identify the first retired `C3`, verify its post-state, and stop before fetching the caller. |
| [Near RET][ret] selects eight bytes here, checks [stack addition][sp], reads SS:`[RSP]` as `:R`, checks the target, writes sign-extended RSP and the 48-bit IP. | Require an initialized, readable little-endian return slot, a canonical return target and post-pop pointer. Prove RIP equals that word, RSP advances by 8, the slot stays intact, and RBX, RBP, R12–R15 are preserved. Check these before erasing the linkage read from the IR observation. |

For a [System V contract][abi], also require entry RSP ≡ 8 mod 16 and
preserve the required ABI frame. In particular, the codec’s default
`rsp = 64` does **not** satisfy this congruence. Use an aligned layout or
prove an address translation for a replay at abstract offsets. The helper
needs its ten writable red-zone bytes. No caller return-slot value is
provided by the raw interpreter.

## Harvard memory

1. **Routing.** [Fetch][step], [prefixes][prefix], opcode extensions,
   ModR/M, SIB, [displacements][sib] and immediates use `:X`. [Ordinary
   operands][operands] and RET use `:R`. [Effective memory access][memory]
   passes the kind to [`rb` / `wb`][rb]. In application view these bypass
   page tables, process bytes from low to high addresses and translate a
   48-bit linear address to 52 bits. `rb` drops the kind before
   [`memi`][memi] calls `__read_mem(Read_plain, …, 1)`.
   [Logging][logging] also prints the same read label for both.
2. **Interpretation.** At the tagged boundary read `:X` from the exact
   immutable code value C. Read `:R` and write `:W` in a separate mutable
   data state D. Enforce code extents and initialized data reads. Prove
   all executed fetches lie in C and all writes preserve C. A single RAM
   with a read-only code overlay works only after proving the two address
   sets disjoint and correctly routed on every step. A split handler can
   support equal numeric addresses in different spaces. In particular the
   default data offsets overlap code offsets at base zero. State the
   placement and prove relocation if the base changes.
3. **Address checks.** [Canonicality][canonical] means signed 48-bit.
   [Segmentation][segment] is flat in this mode except FS/GS, unused here.
   [Base-register selection][base] returns `None` and the linear check
   tests alignment only. [Alignment checking][ac] uses CR0.AM, RFLAGS.AC
   and CS.RPL = 3. Disable it explicitly or meet [alignment][aligned] for
   every applicable access. Low canonical, nonwrapping spans simplify the
   64/48/52-bit conversions. Require valid permissions and nonoverlap of
   buffer, result, scratch and linkage. Application view supplies no
   page permissions, allocation, initialization or region tags.
4. **Effects.** The [platform interface][platform] is external.
   `bang_memi` issues write-address and write effects and ignores the
   Boolean write result. `observe_mem_write` is empty. A late byte error
   in `wb` can follow earlier writes. Require reliable sequential RAM for
   the success theorem. Prove grouping into little-endian logical accesses,
   including the eight-byte result store and RET read. Preserve order and
   values. Do not identify a failing wide store with an atomic raw fault
   without a separate failure semantics.

The [C runtime][ram] returns zero for a missing block and [writes bytes][writes]
without the IR’s region or initialization checks. The Lean runtime’s
[register and byte helpers][leanram] can fail on missing entries. Those
helpers do not by themselves implement the old `regfp` externs.
A harness must bind the actual externs, detect missing code and invalid
data, and document any splices. Separate storage alone gives no guarantee
that the intended image was loaded or that a checked step was called.

## What the decoder and executor must establish

The [coverage table](coverage.md) gives a dispatch link for each encoding.
The following groups identify the additional semantics used by these bytes.

| Instruction group | Details to check at the actual RIP |
|---|---|
| Instruction boundaries | [Legacy/REX prefix scan][prefix] starts with budget 15. Check [decreasing-index ModR/M tables and SIB predicate][modrm], [mandatory prefix selection][mandatory], [two-byte decoder][two], [operand size and 15-byte length][size], and [IP arithmetic][ip]. In long mode `2e` is ignored here and repeated `66` consumes bytes. Check each successor, including signed backwards displacements and the put tail jump to codec 0. |
| NOP | [`90` and `0f 1f`][nop] include `66 90` and reachable multi-byte NOPs. Length 11 consumes ModR/M, SIB and disp8. Length 26 is unreachable. Codec 22, 72, 83, 94, 140 and 151 execute on helper paths. Account for the address calculation, **without loading the addressed data**. |
| MOV, LEA and extensions | [Register indexing][gpr] handles REX.R/X/B and low bytes such as SIL and R8B. [32-bit writes][wr32] clear the high half. Distinguish register moves, byte stores and qword stores at 543/567. [Immediate MOV][mov] preserves flags. [LEA][lea] computes an address without dereferencing it. Despite the handler names, `63` uses `x86_movsx` (32 → 64 at 35), `0f be` uses `x86_movsxd` (byte → 64 at 272 or byte → 32 at 292). Check [sign extension][extend] and MOVZX for both register and memory sources. |
| ADD, SUB, CMP, AND, OR, XOR, TEST | [Operand selection and writeback][alu] and [width-specific operations][aluspec] include sign extension of `83` immediates such as `80`, modular arithmetic, and suppression of writeback for CMP/TEST. Check [carry][add], [borrow][sub] and [flag predicates][flags]. Logical operations clear CF/OF and leave AF undefined. [Byte AND][and] at codec 59 reads once and writes once. |
| SHR and SHL | [Immediate count masks][shift] are 31 or 63. Actual counts are SHR32 {3,4,11,18}, SHR64 {7,8,56}, SHL32 {4,7,8,14,15}, SHL64 {32}. All are strictly between 1 and the width. [SHR][shr] and [SHL][shl] define CF, SF, ZF, PF and leave AF, OF undefined here. Exclude the catch-all shift arm by checking /4 or /5. |
| Jcc and JMP | [JE/JNE][jcc] read ZF, JBE reads CF ∨ ZF, JNS reads ¬SF. Taken relative branches use signed displacements from the following PC. An untaken Jcc advances over the displacement without reading it. [JMP][jmp] uses rel8 or rel32. Fetch count need not equal marker size. |
| RET | [C3][ret] at length 25/32 and codec 118/190/240/256/548/572. No call in the put wrapper allocates a second slot. The tail jump uses the original linkage. |

### Undefined values

The [prelude][undef] comments that undefined values return zero. Its actual
definition uses Sail `undefined`. [ACL2 logic][unknown] uses a constrained
`create-undef` and increments a seed. Sail [flag writeback][flagwrite]
takes the low bit of an undefined natural for each masked flag. The stock
[C implementation][cnat] returns zero. The [Lean generator][monad] uses
`trivialChoiceSource` for the V1 interface. Both [v6][choice6] and
[v10][choice10] supply zero for naturals, and [`undefined_nat`][nat]
requests such a choice.

State whether a result concerns **one fixed choice policy** or **all
possible resolutions**. For the latter, prove that control flow and the
chosen outputs are independent of each masked bit, or quantify over
choices in the step semantics and justify the connection to the stock
model. For length, only ZF from SHR is tested, across MOV at entry.
ADD’s flags are overwritten before the next branch. For the codec, track
the live CF/ZF/SF at each use. AF is absent from the raw state. An observed
raw OF byte need not equal a Sail choice. An internal IR trace theorem that
retains every modeled flag uses a different observation from this contract.

### Tool evidence

The [upstream validation guide][validation] describes emulation and
K single-instruction tests. Its last-tested compiler was
[`4f8532ae`][historical]. With the verified [Linux x86-64 0.20.3 archive][archive],
the stock snapshot type-checks with warnings and emits Lean. Reproduce in a
disposable checkout of the pinned reference with the archive’s `bin` on PATH.

```sh
cd model
set -- prelude.sail register_types.sail registers.sail register_accessors.sail \
  opcode_ext.sail memory_accessors.sail init.sail config.sail logging.sail \
  step.sail main.sail
sail --just-check --all-warnings "$@"
out=$(mktemp -d)
sail --lean --lean-output-dir "$out" -o Oracle "$@"
```

Sail reports deprecated syntax, unused variables, unnecessary mutability
and a duplicate `pow2` declaration (ignored in favor of [the library][arith]).
The generated project defaults to [Lean 4.29.0 and lean-sail v6][plugin].
The generated prelude calls `read_mem`, `write_mem_ea` and `write_mem`.
Account for these externs, any changed code, the choice source, assertions,
termination, exceptions and any otherwise unimplemented primitive before
using generated definitions in a kernel proof. Emission supplies no
elaboration or execution evidence. No emulator or generated oracle is
part of this directory.

[rems]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/README.md#introduction
[cfg]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/config.toml.in
[acl2]: https://github.com/acl2/acl2/blob/4fd2eb6bbb3e6a4c66dcbc8aa179272a7a21d51b/books/projects/x86isa/machine/x86.lisp
[filters]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/config_patterns.py
[forms]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/specialTokens.py#L793-L837
[manual]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/manualInterventions.py#L97-L198
[patches]: https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/patches
[ints]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L117-L178
[ash]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L455-L473
[features]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L28-L55
[cpuid]: https://github.com/acl2/acl2/blob/4fd2eb6bbb3e6a4c66dcbc8aa179272a7a21d51b/books/projects/x86isa/machine/cpuid.lisp#L62-L87
[hooks]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/opcode_ext.sail#L39-L58
[build]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/Makefile#L14-L45
[init]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/init.sail
[config]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/config.sail
[mode]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/main.sail#L5-L19
[modep]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/modes.sail#L31-L37
[regs]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/registers.sail
[regtype]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_types.sail
[rip]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_accessors.sail#L4-L24
[step]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L2416
[errors]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L61-L70
[halt]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/main.sail#L22-L58
[ret]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/subroutine.sail#L77-L109
[sp]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L274-L284
[abi]: ../../../Silmaril/X86/FnContract/Defs.lean
[prefix]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L88-L149
[sib]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L405-L476
[operands]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L781-L838
[memory]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/memory_accessors.sail#L81-L111
[rb]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L677-L709
[memi]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L604-L632
[logging]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/logging.sail#L57-L64
[canonical]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/application_level_memory.sail#L1-L10
[segment]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/segmentation.sail#L251-L264
[base]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/memory_accessors.sail#L18-L48
[ac]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L755-L765
[aligned]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/top_level_memory.sail#L29-L44
[platform]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/lib/regfp.sail#L220-L240
[ram]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/lib/rts.c#L160-L176
[writes]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/lib/rts.c#L260-L297
[leanram]: https://github.com/rems-project/lean-sail/blob/e4745c82fe329f162700020dcd31da6b342473b9/Sail/ConcurrencyInterfaceV1.lean#L173-L227
[modrm]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prefix_modrm_sib_decoding.sail#L74-L185
[mandatory]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/auxiliary.sail#L3-L17
[two]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/two_byte_opcodes_dispatch.sail#L2767
[size]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L913-L963
[ip]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/decoding_and_spec_utils.sail#L77-L91
[nop]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/exchange.sail#L80-L106
[gpr]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L19-L111
[wr32]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L201-L247
[mov]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/move.sail#L95-L106
[lea]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/move.sail#L152-L167
[extend]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/move.sail#L171-L262
[alu]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic.sail#L123-L151
[aluspec]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic_spec.sail
[add]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/add_spec.sail#L39
[sub]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/sub_spec.sail#L36
[flags]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rflags_spec.sail
[and]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/and_spec.sail#L4-L14
[shift]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rotate_and_shift.sail#L59-L113
[shr]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/shifts_spec.sail#L287-L364
[shl]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/shifts_spec.sail#L86-L162
[jcc]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/conditional.sail#L4-L72
[jmp]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/jump_and_loop.sail#L4-L18
[undef]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L76-L82
[unknown]: https://github.com/acl2/acl2/blob/4fd2eb6bbb3e6a4c66dcbc8aa179272a7a21d51b/books/projects/x86isa/machine/register-readers-and-writers.lisp#L1402-L1468
[flagwrite]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L521-L614
[cnat]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/lib/sail.c#L408-L411
[monad]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/src/sail_lean_backend/pretty_print_lean.ml#L1517-L1520
[choice6]: https://github.com/rems-project/lean-sail/blob/c816ea7ad03cce98d51acee252540fd4215fede8/Sail/ConcurrencyInterfaceV1.lean#L14-L24
[choice10]: https://github.com/rems-project/lean-sail/blob/e4745c82fe329f162700020dcd31da6b342473b9/Sail/ConcurrencyInterfaceV1.lean#L14-L24
[nat]: https://github.com/rems-project/lean-sail/blob/e4745c82fe329f162700020dcd31da6b342473b9/Sail/ConcurrencyInterfaceV1.lean#L130-L151
[validation]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/translator/validation/Readme.md#compiling-the-model
[historical]: https://github.com/rems-project/sail/tree/4f8532ae30019834557ecb6cf8e7d10fe7917bfb
[archive]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/sail/toolchain.sh
[arith]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/lib/arith.sail
[plugin]: https://github.com/rems-project/sail/blob/60695b1ea377048f0adc39c62671cd099b2ed9f6/src/sail_lean_backend/sail_plugin_lean.ml#L97-L100
