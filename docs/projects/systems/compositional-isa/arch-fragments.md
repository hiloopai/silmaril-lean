# Architecture fragments

Single x86-64 and RV64I instructions on typed register footprints, through one generic API
over [register layouts](register-layout.md) and [register fragments](register-fragments.md).
Each architecture fixes one register schema (a `Finmap` from typed cell names to kinds). Each
instruction has a typed id, a minimal footprint (a `RegisterLayout.Footprint` of the schema)
and a step on the storage of exactly that footprint. The step is framed into the schema by
`Footprint.frame` and into the whole architectural state by a lens. The fragments have no
memory or decoder. A separate [FCHS bridge](#fetched-fchs) connects one fragment to fetch,
decode and retirement.

Every module builds with `--wfail`. Nothing uses `sorry` or adds an axiom. The pinned audits
at the end of [`Examples.lean`](../../../../Silmaril/Machine/ArchFragment/Examples.lean) list at
most `propext`, `Classical.choice` and `Quot.sound`. Concrete runs are checked by the kernel
(`decide +kernel` or `rfl`).

## Modules

| Header | Contents |
| --- | --- |
| [`Machine/ArchFragment/Schema`](../../../../Silmaril/Machine/ArchFragment/Schema/Defs.lean) | `schemaOf`, `Schema` (typed keys and kinds, complete key list), `layout`, `fp`, `Storage`, `fileEquiv`, `localEquiv`; the footprint as a layout of its own `sub` with `incl : Rename (sub p) layout` (`Rename.ofNames`) and `subEquiv`; aliases `viewAt` (`RegisterLayout.view`). Laws: `frame_comp_localEquiv`, `frame_incl`, `incl_liftM` |
| [`Machine/ArchFragment/Arch`](../../../../Silmaril/Machine/ArchFragment/Arch/Defs.lean) | `Arch M`: `fp`, `regs`, `localStep`, `toLayoutFrag`, `sem`, `toFrag`, `schemaHom`, `single`/`point`/`singleHom`, `familyMap`/`family`, `restrict`, `onCarrier`/`carrierHom`; `writeKey` |
| [`Machine/ArchFragment/RiscV`](../../../../Silmaril/Machine/ArchFragment/RiscV/Defs.lean) | RV64I `ADD`, `ADDI`, `ADDW` |
| [`Machine/ArchFragment/X86`](../../../../Silmaril/Machine/ArchFragment/X86/Defs.lean) | x86-64 `ADD`, `ADDSS`, `VPXOR` (VEX.256), `VPXORD` (EVEX.512, unmasked), `FCHS`; the aliases `xmmAlias`, `ymmAlias` |
| [`Machine/ArchFragment/X86/Fchs`][bridge] | `step_eq` and `step_neg` for executable `D9 E0`, `fields_flip` and `decode_flip` for 80-bit images |
| [`Machine/ArchFragment/Examples`](../../../../Silmaril/Machine/ArchFragment/Examples.lean) | Concrete checked runs, families, common carriers, promotion along renamings, aliases, axiom pins |

Proofs longer than a few lines are in `Silmaril/Proofs/Machine/ArchFragment/`. The x86 and
RISC-V modules use only public headers of the existing models (`Silmaril.X86`,
`Silmaril.X86.Features`, `Silmaril.X86.Float`, `Silmaril.RiscV`, `Silmaril.RiscV.Ext`,
`Silmaril.Numeric.Ieee754.Std.ProfileBridge`), never their `Raw` trees.

## Schemas: typed keys on the published layout API

Frames, widening, joins, renamings and promotion are those of `Machine/RegisterLayout`. This
project adds only what typed keys need.

* **The schema.** A `Schema` has an inductive type of cell names (`Key`), kinds, values
  `V : Kind → Type`, `kindOf : Key → Kind` and a complete list of distinct keys. `S.layout` is
  `schemaOf kindOf keys`, a `Finmap`. RISC-V has one kind (words). x86 has six: words, flags,
  512-bit vectors, 64-bit masks, MXCSR and the x87 state.
* **Footprints.** `S.fp p : Footprint S.layout` is `Footprint.ofList` of the keys satisfying
  `p`. Footprints are ordered by `⊆` and joined by `∪`. A common carrier is any
  footprint containing the instructions' footprints, such as their join.
* **One coherence.** `kind S.layout r` is a `Finmap.lookup`, and it does not compute for a
  symbolic key such as `zmm i` with `i` a variable. `Val (zmm i)` is `BitVec 512` by
  definition. Two equivalences transport cells along `kind_layout`:
  `fileEquiv : RegisterSubset V S.layout ≃ ∀ k, Val k` and
  `localEquiv : Footprint.Local V (S.fp p) ≃ S.Storage p`.
  `frame_comp_localEquiv` proves that typed storage framed through `Footprint.frame` is
  `RegisterFrame.subset` on the typed file. Steps are written and proved on typed storage, and
  `Arch.sem_eq_subset` carries every result to the schema framing.
* **The footprint as a layout.** `S.sub p` is the schema restricted to `p`, a `Finmap` of its
  own. `S.incl p : Rename (S.sub p) S.layout` is `Rename.ofNames` with the identity on names,
  and its conditions are proved once for all footprints. `frame_incl` proves that the frame of
  this renaming is the footprint frame. This is the bridge that
  [register layout guide](register-layout.md#not-here-yet) lists as missing.
* **Aliases are views.** `S.viewAt k v` is `RegisterLayout.view` of the cell `k` through a lens
  `v` on its values. On x86, XMMi and YMMi are `viewAt (zmm i) xmmLow` and `ymmLow`.

## The generic API

`Arch M` has a schema, the whole state `State`, a lens `fields` from `State` to the typed file,
typed instruction ids, a footprint predicate for each id, and a step on the typed storage of the
footprint. The following are derived:

* `A.toLayoutFrag : LayoutFrag`, the architecture on its schema, with each step framed by
  `Footprint.frame`;
* `A.sem i`, the step on the whole state through `A.regs`;
* `A.toFrag : Frag M`, and `A.schemaHom` from `LayoutFrag.toFrag.obj A.toLayoutFrag`;
* `A.single i : LayoutFrag`, one instruction on `sub`, and `A.singleHom i : A.single i ⟶ A.point i`
  along `incl`;
* `A.onCarrier S G h` and `A.carrierHom`, through `Footprint.widen`;
* `A.familyMap S` and `A.family S`, families of ids as partial maps.

The laws are in `Arch/Thms.lean`:

* `sem_eq_subset`: the schema framing is the typed-key framing;
* `sem_get_of_not_mem` and `toLayoutFrag_sem_of_not_mem`: every key or register outside the
  footprint is untouched (`Footprint.frame_liftM_of_not_mem`);
* `sem_eq_widen`: independence of the carrier (`Footprint.frame_comp_widen`);
* `promote_single`: `(A.single i).promote (incl …) = A.point i` (`LayoutFrag.promote`);
* `familyMap_mono`, `familyMap_compatible`, `familyMap_join`, `isLUB_familyMap`: families are
  ordered by extension, any two are compatible, and the family of `S || T` is their join.

## RISC-V (RV64I)

`ADD rd, rs1, rs2`, `ADDI rd, rs1, imm`, `ADDW rd, rs1, rs2` on the 32 integer registers; the
PC is outside the schema. Values come from `RegOp.eval .add`, `ImmOp.eval .add` and
`Ext.RegWOp.eval .add`. `x0` is never in a footprint (`footprint_zero`): as an operand it reads
zero without storage, as a destination it is not written. `sem_eq` and `compute_step_eq` show
the framed step is exactly `Ext.Compute.step` with the PC left alone.

## x86-64

All five instructions are on one carrier, `X86.Features.State`, with keys `gpr r`, `flags`,
`zmm i` (512 bits, i < 32), `k i`, `mxcsr` and `x87`; RIP and the FS base are outside the
schema. Outcomes are in `Except Features.Fault`: `#XM` for unmasked SIMD floating-point
exceptions, `#MF` for a pending unmasked x87 exception. Nothing is undefined behaviour or
`unmodeled`.

| Instruction | Footprint | Agreement with the existing model |
| --- | --- | --- |
| `ADD r64, r64` | `gpr d`, `gpr s`, `flags` | `add_sem`: `X86.Instr.exec` on the register form; wrapping sum, all six flags |
| `ADDSS xmm, xmm` (legacy SSE) | `zmm d`, `zmm s`, `mxcsr` | `addss_exec`: `Features.floatExt.exec`, through `retire`; the result is put through the XMM lens of the cell (`writeXmmLegacy_eq`), and `addss_upper128` gives bits 511:128 kept; `addss_value_std`: the value is `Std`'s `Isa.x86SSE` binary32 addition via `ProfileBridge.add32` (DAZ clear, FZ inactive, finite operands, in range) |
| `VPXOR ymm, ymm, ymm` (VEX.256) | three `zmm` keys | `vpxor256_exec`: `Features.Avx.exec`; `vpxor256_zmm_high`: bits 511:256 of the destination are zero |
| `VPXORD zmm, zmm, zmm` (EVEX.512, unmasked) | three `zmm` keys, no `k` key | written from the Intel SDM (Vol. 2C, PXOR); the model has no EVEX semantics to compare with. `vpxordZ_sem`, `vpxordZ_lane`, `footprint_vpxordZ_k` |
| `FCHS` | `x87` | `fchs_exec`: `Features.Fpu.exec`, never `unmodeled`; `fchsX87_regs`: only the physical slot of ST(0) under TOP can change |

The `Examples` check:

* RISC-V: the instruction on its own layout `{x1, x2, x3}`, promoted along a hand-written
  allocation `Rename.ofNames` (x1 ↦ x4, x2 ↦ x5, x3 ↦ x8, conditions checked by `decide`), is
  `ADD x8, x4, x5` on the schema;
* RISC-V: the same instruction as a `LayoutCFrag` with a fall-through address, promoted into the
  schema with the identity address map;
* x86: the XMM alias reads the VEX.256 result.

They also check the overlap of views (a VEX.256 write to ZMM0 changes the XMM0 view and
zeroes bits 511:256; an SSE write keeps a marker in bits 207:200), x87 TOP-relative slots with
tags, masked and unmasked stack underflow and the pending `#MF` fault, and untouched registers,
RIP and opmasks.

## Fetched FCHS

[`Fchs.step_eq`][bridge] relates the fragment input `s` to the machine input
`m = ⟨s, mem⟩`. It requires `mem.fetchBytes s.core.rip.toNat 2 = some [0xD9, 0xE0]`
and pairwise-disjoint extension decoders including `Fpu.ext`. The [proof][proof]
uses `fetchBytes_prefix_fetchWindow`, [`Fpu.decode_encode_append`][codec] and
[`Fpu.step_ext`][dispatch] to establish decoder selection for any suffix. The fetch
supplies execute permission for both bytes. The exit address is arbitrary.

If x87 is absent, [`Features.step`][machine] reports `featureUD .x87`. Otherwise
[`fchs_exec`][x86-laws] transports the entire `arch.sem .fchs s` outcome. On
`.ok t` the machine retires to `⟨t.advance 2, mem⟩`. RIP becomes `s.rip + 2`
as a 64-bit word. Memory and all non-x87 state apart from RIP are unchanged.
On `.error f` it reports `.fault f` without a successor.

| x87 concern | Checked scope and remaining limits |
| --- | --- |
| Opcodes | The [canonical codec][codec] and [executor][exec] also cover `FXCH ST(i)` (`D9 C8+i`). Only FCHS has a fragment and a fetched-step proof here. No claim for alternative encodings or other x86 machines. |
| Stack and tags | With x87 enabled, ES clear and ST(0) occupied, `step_neg` gives the exact `writeSt`, `raise`, `setC1` update. TOP and the control word are preserved. `fchsX87_regs` preserves every other physical register. The written tag is recomputed, so an inconsistent input tag need not survive. [FIP, FDP and FOP are absent][state]. |
| Status and exceptions | With x87 enabled, ES set gives `#MF` with the original status. With ES clear and ST(0) empty, masked invalid delivers the indefinite. Unmasked invalid holds the destination and sets ES for a later waiting instruction. Both retire with IE and SF set. `raise` also checks pre-existing exception flags against the masks. |
| Extended format and NaNs | In `step_neg`, bit 79 flips. `fields_flip` preserves the exponent and full significand, including J, the quiet bit and payload. `decode_flip` gives [`Datum.neg`][datum] under [`Std.X87.decode .hardware`][encoding] for every image. The datum forgets NaN sign and payload and uses a signaling-NaN marker for unsupported encodings. |
| Rounding and arithmetic | FCHS needs no rounding or precision assumption. The [arithmetic lane][arith] has separate rounding and NaN rules. The [executor][exec] leaves reserved precision on operations requiring it and biased results of unmasked register overflow/underflow unmodeled. No x87 arithmetic, exception-flag or NaN-selection equivalence to [`Std.Isa.x87`][isa] or `ProfileBridge` follows. |

[`Fchs.step_extended80`][typed] reads ST(0) before and after retirement with
[`X87Extended80.ofBits`](x87-extended80.md), under the same hypotheses as
`step_neg`. For input `a` and output `b` it proves

```lean
b = { a with signExp := a.signExp ^^^ 0x8000 } ∧
  b.classify = a.classify ∧ b.datum = a.datum.neg
```

The `UInt16` word changes only in its sign bit. The whole `UInt64` significand
survives, even for pseudo-denormals and unsupported images. No canonicalization
is applied. The mathematical format has 64 bits of precision and maximum
exponent 16383. The ISA's 24-, 53- and 64-bit precision settings, rounding
direction and exception masks are separate controls. FCHS does no rounding.

The [kernel examples and axiom checks][checks] cover a signaling NaN at TOP = 3,
signed zeros, a pseudo-denormal, a pseudo-NaN, retagging, both empty-stack
responses, pending `#MF` and feature-check precedence at the end of an
executable region. Run them with

```sh
lake build --wfail +Silmaril.Machine.ArchFragment.X86.Fchs.Examples
```

A next register-only slice can reuse the `x87` key and `Fpu.step_ext` for
`FXCH`. It needs a fragment law for both TOP-relative destinations, including
`i = 0` and empty operands. Rounded operations separately need a comparison of
`Fpu.Arith.eval` and `finishReg` with the standard value and exception rules.

## Limitations

* Every footprint here is a footprint of one fixed schema. Joining layouts whose kinds might
  conflict, or renamings that change kinds, are out of scope.
* Steps are written on typed storage, not directly on `Footprint.Local`, because `kind` does
  not compute for symbolic keys. `frame_comp_localEquiv` is the one cast lemma that connects
  them.
* x86 `ADD` covers the 64-bit register-direct form only; 32/16/8-bit views are documented as
  views of the `gpr` key, not modelled as separate steps.
* AVX-512: one unmasked EVEX.512 register form only. No EVEX decoding, no merge- or
  zero-masking, no EVEX.128/256 forms, no broadcast or memory forms, no feature or `#UD` checks.
* x87 coverage is limited to [FCHS and its sign-change law](#fetched-fchs).
* RISC-V: no memory, branches, M, F or D extensions, CSRs or traps.
* No memory operands anywhere; RIP and PC advance belong to retirement
  (`ArchFragment.X86.retire`) or `Ext.Compute.step`, outside the footprints.

[bridge]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Thms.lean
[typed]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Extended80/Thms.lean
[proof]: ../../../../Silmaril/Proofs/Machine/ArchFragment/X86/Fchs.lean
[checks]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Examples.lean
[x86-laws]: ../../../../Silmaril/Machine/ArchFragment/X86/Thms.lean
[machine]: ../../../../Silmaril/X86/Features/Machine.lean
[state]: ../../../../Silmaril/X86/Features/State.lean
[codec]: ../../../../Silmaril/X86/Features/Ext/X87/Encoding.lean
[dispatch]: ../../../../Silmaril/X86/Features/Ext/X87/Lattice.lean
[exec]: ../../../../Silmaril/X86/Features/Ext/X87/Semantics.lean
[arith]: ../../../../Silmaril/X86/Features/Ext/X87/Arith.lean
[encoding]: ../../../../Silmaril/Numeric/Ieee754/Std/Encoding.lean
[datum]: ../../../../Silmaril/Numeric/Ieee754/Std/Format.lean
[isa]: ../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean
