# Checked bindings for the logical x86 step frontier

`Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.machineBindings` takes a total
interpretation of 7 remaining declarations. It completes the original
33-entry interpretation before supplying it to the existing step/run
composition. The checked step body and the run's recursive admission are
reused in the same admitted model.
[Composition](acl2-x86-run-checked-step.md) · [Definitions][defs]

| Installed identity | Arity | Interpretation |
| --- | --- | --- |
| `ACL2::MV-NTH` | 2 | Standard object projection over the cons spine |
| `BITOPS::PART-SELECT-LOW-HIGH$INLINE` | 3 | Checked logical bit selection in argument order `x`, `low`, `high` |
| `COMMON-LISP::EQL` | 2 | Logical object equality |
| `COMMON-LISP::NOT` | 1 | T exactly on NIL |
| `X86ISA::!EVEX-PREFIXES->BYTE0$INLINE` | 2 | Replace bits 0–7 of the fixed 32-bit container |
| `X86ISA::!EVEX-PREFIXES->BYTE1$INLINE` | 2 | Replace bits 8–15 of the fixed 32-bit container |
| `X86ISA::!INHIBIT-INTERRUPTS-ONE-INSTRUCTION` | 2 | Total persistent Boolean writer |
| `X86ISA::!MS` | 2 | Total persistent MS writer with a NIL default |
| `X86ISA::!VEX-PREFIXES->BYTE0$INLINE` | 2 | Replace bits 0–7 of the fixed 24-bit container |
| `X86ISA::!VEX-PREFIXES->BYTE1$INLINE` | 2 | Replace bits 8–15 of the fixed 24-bit container |
| `X86ISA::ADD-TO-*IP$INLINE` | 4 | Logical pointer addition with canonical and segment-limit branches |
| `X86ISA::APP-VIEW` | 1 | Total logical persistent-record reader |
| `X86ISA::ENABLE-PERIPHERALS` | 1 | Total persistent Boolean reader |
| `X86ISA::FAULT` | 1 | Checked logical record read |
| `X86ISA::HANDLE-EXCEPTIONS` | 1 | Total persistent Boolean reader |
| `X86ISA::INHIBIT-INTERRUPTS-ONE-INSTRUCTION` | 1 | Total persistent Boolean reader with a NIL default |
| `X86ISA::MS` | 1 | Checked logical record read |
| `X86ISA::ONE-BYTE-OPCODE-MODR/M-P$INLINE` | 2 | Logical metadata lookup with an ACL2::X default |
| `X86ISA::PREFIXES->ADR$INLINE` | 1 | Address-size field of the fixed-width object |
| `X86ISA::PREFIXES->NUM$INLINE` | 1 | Count field of the fixed-width object |
| `X86ISA::PREFIXES->NXT$INLINE` | 1 | Next-byte field of the fixed-width object |
| `X86ISA::READ-*IP$INLINE` | 2 | Total logical pointer read with the pinned mode and CS.D branches |
| `X86ISA::RIP` | 1 | Total persistent signed 48-bit RIP reader with zero as its default |
| `X86ISA::SELECT-ADDRESS-SIZE$INLINE` | 3 | Total width selection using mode, override, and the checked CS.D projection |
| `X86ISA::X86-DECODE-SIB-P` | 2 | Total predicate over the fixed ModR/M fields and the ACL2 address-size flag |
| `X86ISA::X86-OPERATION-MODE` | 1 | Total logical mode query using the IA32_EFER.LMA and CS.L fields |

The resolver delegates `MV-NTH`, `EQL`, and `NOT` to the checked
package-and-arity lookup. The two status reads use the record rules,
object order, and environment and TLB predicates already used by the run.
`fault_agrees` and `ms_agrees` identify each installed step denotation
with its named interpretation in the admitted run model for every standard
object and every remaining table. Neither theorem requires pointwise
agreement as an input.
[Pure helper equations](../logic/acl2-pure-helpers.md) ·
[Logical record model](acl2-x86-tlb.md) · [Agreement theorems][thms]

`partSelectLowHigh_agrees` identifies the arity-three binding with the
translated logical Bitops body for every standard payload and pair of bounds.
[Bit-selection correspondence](../logic/acl2-bit-selection.md) · [Agreement theorems][thms]

`prefixesAdr_agrees`, `prefixesNum_agrees`, and `prefixesNxt_agrees`
identify the unary bindings with the corresponding translated ACL2 bodies
for every standard object. `PREFIXES-FIX$INLINE`, `LOGHEAD$INLINE`, and
`PART-SELECT-WIDTH-LOW$INLINE` are internal to the checked projection terms.
[Projection correspondence](../logic/acl2-prefixes-projections.md) · [Agreement theorems][thms]

`appView_agrees` proves that the installed unary reader evaluates the
public translated body on every standard object. The proof uses the
persistent `XR :APP-VIEW NIL` path and its ordered record repair and
lookup equations. NIL reads as T. The helper interpretations are
total, and the input type remains `Object`.
[Reader admission](acl2-x86-logical-schema.md#total-persistent-reader-admission) · [Agreement theorems][thms]

`enablePeripherals_agrees` and `handleExceptions_agrees` use the same
total persistent XR path. Both return T for NIL and for encodings whose
record repair discards the entry spine.
[Boolean reader admission](acl2-x86-logical-schema.md#persistent-boolean-scalar-readers)

The interrupt-inhibition reader uses the same path with NIL as its
fallback. Its unary binding agrees with the checked public body on all
objects. The arity-two writer uses the checked Boolean fix and sparse
setter with the translated outer repair and bad-tail reconstruction.
[Interrupt-inhibition writer](acl2-x86-logical-schema.md#interrupt-inhibition-writer)

`msWriter_agrees` checks the same write path with the native MS identity
fix and NIL default.
[MS writer admission](acl2-x86-logical-schema.md#persistent-ms-writer)

`rip_agrees` checks the public RIP reader against the translated persistent
`XR :RIP NIL` path on every standard object.
[RIP reader admission](acl2-x86-logical-schema.md#persistent-rip-reader)

`sib_agrees` checks the translated predicate and its two generated ModR/M
projections on all standard objects. The fixed-width helpers and ACL2
truth convention determine the off-guard cases.
[Pinned sources, exact frontier and reproduction](acl2-x86-sib-predicate.md)

Each packed setter agrees with its own translated wrapper. The four proofs
share the total `PART-INSTALL-WIDTH-LOW` equation and its per-bit update law.
[Packed setter equations and precise layouts](acl2-x86-packed-prefix-setters.md)

`selectAddressSize_agrees` checks the translated width selector on every
standard object. The non-64-bit branch uses the checked persistent indexed
read and fixed-width projection of CS.D.
[Pinned branch and record equations](acl2-x86-address-size.md)

`operationMode_agrees` checks the pinned mode query and its 64-bit mode
predicate on every standard object. It uses the checked CS reader
and the new indexed logical MSR reader.
[Mode and prerequisite equations](acl2-x86-operation-mode.md)

`readIp_agrees` checks the pinned logical pointer read for every mode and
state object. It reuses RIP and the CS.D projection, with separate
`N16` and `N32` equations for the compatibility branch.
[Pointer read and width equations](acl2-x86-read-ip.md)

`addIp_agrees` checks the translated pointer sum, canonical and segment
bounds, and the logical two-element result on every standard object.
[Pointer addition and result equations](acl2-x86-add-ip.md)

`opcodeModrm_agrees` checks the logical array lookup over the two
certified one-byte tables, including the exact default for an absent key.
[One-byte ModR/M metadata](acl2-x86-opcode-modrm.md)

`installed_exact` checks the twenty-six pairs in the table against the pinned
step frontier. `remaining_entries_exact` lists the precise 7 pairs left
after installing the ModR/M query on the 8-root frontier.
`remaining_iff` relates the remaining arity declarations to the original
manifest with the installed pairs removed. `extend_of_remaining` preserves
the supplied interpretation of each remaining entry.
[Original frontier and source agreement](acl2-x86-step.md) ·
[Historical audit](acl2-x86-frontier-audit.md) ·
[Frontier theorems][thms]

The step defining equation, the original recursive run equation, and the
exported `X86-RUN-HALTED` sentence hold for any interpretation of the 7
remaining entries in the same specialized model. Those entries include
`X86ISA::GET-PREFIXES` and dispatcher calls. Their
semantics, execution and raw stobj correspondence are outside this slice.
[Seven-binding inventory and checked timestamp phase](acl2-x86-peripheral-counter.md)

## Verify

```sh
lake build --wfail +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests \
  +Silmaril.Logic.ACL2.Standard.FixedWidth.Tests
PYTHONSAFEPATH=1 make check CHECK_TARGETS='+Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests +Silmaril.Logic.ACL2.X86Run.WithStep.Tests +Silmaril.Logic.ACL2.Standard.FixedWidth.Tests'
```

The tests check the installed reader results on the native status
observations, both run early exits with arbitrary remaining bindings,
the installed projections on the pinned native object observations,
and package, suffix, and arity checks. The axiom audit
permits `propext`, `Classical.choice`, and `Quot.sound`.
[Regressions][tests]

[defs]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Defs.lean
[thms]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Thms.lean
[tests]: ../../../Silmaril/Logic/ACL2/X86Run/WithStep/Frontier/Tests.lean
