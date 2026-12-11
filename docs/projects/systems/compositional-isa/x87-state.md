# Compositional x87 state

## Storage and the CPU boundary

The [physical bank][bank] has eight slots indexed by `Fin 8`. Its only dependencies
are the functional register file and [two-word storage][storage]. No operation on
the bank decodes a number. Signs of zeros, explicit integer bits, unsupported
encodings, NaN payloads and bits in empty slots all survive. The [update laws][laws]
give read-after-write, the frame at other indices, shadowing and commutation.

`State` extends the bank with the exact status, control and full tag words of
[Features.X87][features]. TOP lives in status bits 13–11. Logical ST(i) selects
physical (TOP + i) mod 8. Tag 3 denotes empty. ES (status bit 7) signals a
pending exception. The control word supplies masks, precision and rounding.
This model contains no heap, instruction pointer, opcode or operand address.
The feature machine omits the last-instruction and last-data fields FIP, FOP
and FDP. Adding those fields would require a new contract with the CPU.

The [adapter][adapter] reuses the [x86 stack rules][exec]. Structural push
decrements TOP and writes ST(0) with a computed tag. Pop marks the old ST(0)
empty and increments TOP without erasing data. Neither primitive checks for
an exception. The calling instruction chooses delivery, hold or fault.

The [bridge theorems][bridge] prove both round trips on arbitrary states,
including inconsistent tags, and identify the complete physical image and each
environment word. Installation preserves the whole integer core (including
RIP and flags), ZMM, opmask and MXCSR. Retirement is a separate operation.

The [structural stack laws][slots] describe the unique physical tag affected
by a logical write, push or pop. A pushed image occupies ST(0). A pop leaves
ST(7) empty. With no assumptions about tag consistency or TOP, `push_shift`
and `pop_shift` track both the image and emptiness of each surviving logical
position. `pop_push_frame` covers positions 0 through 6. The old ST(7) was
overwritten, so a push followed by a pop need not restore its bits, even if
it was initially empty.

## State-local instructions

[PureOp][pure] has no CPU or memory parameter. `eval` returns either the
complete next local state or a fault/unmodeled outcome. A held result retires
with status changes. ES can then fault the next waiting instruction with
the exact status word. Non-waiting FNINIT and FNCLEX skip this check.

| Forms | Local contract |
| --- | --- |
| FCHS | Reuses [fchsX87][fchs] for both occupied and empty ST(0), including masked and unmasked underflow. |
| FINCSTP, FDECSTP, FWAIT, FNINIT, FNCLEX | TOP and C1, pending check, reset or clear as in the feature machine. |
| FLD ST(i), FST(P) ST(i) | Source underflow, stack overflow, destination tag and conditional pop. |
| Register ADD, MUL, SUB(R), DIV(R) | Both destination directions and the ST(i) pop forms. Reuses precision, rounding, arithmetic and exception disposition. Reserved precision and unmodeled register results stay unmodeled. |

[`pure_exec`][pure-thms] identifies the full decoded `Fpu.exec` outcome with
`commit` of the projected computation. Success installs x87, advances RIP by
the supplied length and preserves memory. Faults have no successor. The
theorem does not require ordinary inputs or masked exceptions. `fetched_fchs`
specializes the [typed D9 E0 proof][typed] under disjoint decoders including
x87, successful fetch, enabled x87, clear ES and occupied ST(0). It identifies
the complete retirement, sign bit, encoding class and negated datum.

FNSTSW AX writes the integer core. FCMOVcc reads flags and F(U)COMI(P)
writes flags. These instructions require a larger footprint. The remaining
local opcodes are outside this family.

## Free execution and operand boundaries

[Op][mem] injects `PureOp` with `.localOp`. A `.memory` operation takes an
already resolved 64-bit address. `MemOp.plan` chooses a completed outcome, a
read with a response-dependent continuation, or a write with a success
outcome. [Lowering][lower] builds a finite `FreeI x86Interface Outcome` on
the [Sail V2 x86 interface][sail]. Each access uses the ordinary read or
write descriptor and zero capability tags. Read replies contain exactly the
requested number of bytes. Write replies acknowledge completion. Either
reply can abort, which ends the instruction with a data fault.

| Entry point | [Checked contract][mem-thms] |
| --- | --- |
| `Op.free`, `Op.evalM` | `free_local` returns the pure outcome with no requests. `evalM_local` returns the same outcome under any `Monad` with a `MonadInterface x86Interface` handler. `evalM_bind` needs `LawfulMonad` to commute the fold with composition. |
| `Op.region` | Adapts the tree to [Regions][regions]. `resume` attaches a suffix only on retirement. Faults and unsupported results carry the incoming local state. |
| `Decoded.run` | `decoded_exec` equates the full result after log erasure to `Fpu.exec`. `retire_frame` recovers the local successor and frames the rest of the CPU up to RIP advancement. |
| `Decoded.step` | `step_eq` relates fetched execution to the feature-checked adapter given disjoint decoders including x87, a successful decode at RIP and execute permission for the decoded length. `disabled` gives feature-UD and an empty operand log. |

Initial memory and all intervening effects belong to the handler. The
[concrete adapter][concrete] resolves the addressing mode with `Ext.Mem.addr`
using the integer core and next RIP. It uses `.whole` exclusively, matching
one `Process.Memory.readBytes` or `writeBytes` per attempted operand. This
handler checks non-wrapping spans and permissions, and requires backing for
reads. Process writes can fault. The flat SC/TSO write handlers always acknowledge them.
`whole_frame` confines changes to a successful write's byte span, preserving
mappings. `whole_trace` and the decoded log laws identify the exact command
and handler reply, or the empty log when no access occurs. The original
interpreter exposes outcomes only. These additional observations cover
operand exchanges, excluding instruction fetch.

For abstract experiments, `.cut n` allows one boundary after the first n bytes. It uses two requests only for an interior cut of a non-wrapping
span. Otherwise it uses the whole request. Each reply determines whether
execution continues. [Regions branches][regions] expose these boundaries to
schedulers. `cut_read_ok` concatenates low then high bytes. `cut_write_abort`
exhibits a possible reply branch. Given the two handler steps,
`cut_write_fault` proves the exact log, final handler state and data fault.
There is no rollback, even if the failing step changes the handler state.
Only a successful final reply can commit a pop. For example, a writable
eight-byte prefix of a ten-byte operand can survive a two-part store whose
last two bytes fault. The same whole-range store fails without writing.
There is no claim of hardware atomicity, equivalence across granularities,
a TSO refinement, or a particular interleaving.

## Memory coverage and limits

All covered decoded forms include no-wait versus pending checks, holds,
data faults where an access is issued, and complete retirement or unmodeled
outcomes. Bytes are little-endian via `Fpu.ofLe` and `Fpu.toLe`.

| Forms | Format and order |
| --- | --- |
| FLD m32/m64/m80 | Read before stack overflow handling. Narrow loads reuse conversion and signaling-NaN quieting. An unmasked denormal can push and set ES. m80 preserves the image. |
| FST m32/m64, FSTP m32/m64/m80 | Check exception disposition before writing. Holds issue no request. Rounding, indefinite delivery, flags and pop follow the destination and reply. |
| FLDCW, FNSTCW, FNSTSW m16 | Two bytes. FLDCW normalizes control and rechecks sticky flags. The stores skip pending checks. |
| FLDENV, FRSTOR | 28 or 108 bytes. Control, status and tag are the low words at offsets 0, 4 and 8. FRSTOR reads logical ST(0) through ST(7) from offset 28, ten bytes apart, using the restored TOP. FLDENV retains the data. Both keep empty tags and recompute occupied tags through `loadEnv`. |
| FNSTENV, FNSAVE | No-wait, unmodeled, no requests. No saved image, masking or reset is specified by this interpreter. |
| Outside the family | Integer and BCD memory forms, memory arithmetic and comparisons, alternate environment layouts, FXSAVE/XSAVE and their restores. |

The [decoder][codec] accepts canonical encodings, including supported FS and
REX addressing. FWAIT (`9B`) is separate from a following no-wait form.
Redundant prefixes and operand-size overrides are outside the decoder's
subset. The fetched theorem does not cover failed fetch/decode, external
interrupt delivery, OS trap handling, or environment fields absent from
the feature machine. Numerical results agree with the existing arithmetic
implementation. This bridge adds no independent accuracy or hardware claim.

## Verification

From the repository root with the pinned Lean toolchain, run

```sh
m=Silmaril.Machine.ArchFragment.X86.X87State
lake build --wfail +$m.Checks +$m.Stack.Checks +$m.Pure.Checks +$m.Memory.Checks
git ls-files 'Silmaril/Machine/ArchFragment/X87State/*.lean' \
  'Silmaril/Machine/ArchFragment/X86/X87State/*.lean' \
  'Silmaril/Proofs/Machine/ArchFragment/X86/X87State/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  lake env xargs -n 1 -P 4 leanchecker --verbose
```

The [kernel examples][checks] exercise both directions of TOP wraparound and
preservation of a pseudo-NaN after pop. [Local checks][pure-checks] exercise
FADDP, empty-stack delivery and hold, deferred faults, and reserved precision.
[Memory checks][mem-checks] include executable `#guard` regressions for
operand logs, aborts, prefix retention, suffix suppression, addressing and
restore layout. The instruction checks pin the axioms of the bridge theorems.

[bank]: ../../../../Silmaril/Machine/ArchFragment/X87State/Defs.lean
[storage]: ../../../../Silmaril/Numeric/Ieee754/X87Extended80/Storage.lean
[laws]: ../../../../Silmaril/Machine/ArchFragment/X87State/Thms.lean
[features]: ../../../../Silmaril/X86/Features/State.lean
[adapter]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Defs.lean
[bridge]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Thms.lean
[checks]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Checks.lean
[exec]: ../../../../Silmaril/X86/Features/Ext/X87/Semantics.lean
[pure]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Pure/Defs.lean
[pure-thms]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Pure/Thms.lean
[fchs]: ../../../../Silmaril/Machine/ArchFragment/X86/Defs.lean
[typed]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Extended80/Thms.lean
[mem]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Memory/Defs.lean
[lower]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Memory/Transfer.lean
[concrete]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Memory/Concrete.lean
[mem-thms]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Memory/Thms.lean
[regions]: ../../../../Silmaril/Machine/MemInterface/Logged/Regions/Defs.lean
[sail]: ../../../../Silmaril/Machine/MemInterface/V2/X86/Defs.lean
[codec]: ../../../../Silmaril/X86/Features/Ext/X87/Encoding.lean
[pure-checks]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Pure/Checks.lean
[mem-checks]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Memory/Checks.lean
[slots]: ../../../../Silmaril/Machine/ArchFragment/X86/X87State/Stack/Thms.lean
