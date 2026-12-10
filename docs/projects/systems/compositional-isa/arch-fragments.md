# Architecture fragments

Single x86-64 and RV64I instructions on typed register footprints, through one generic API
over [register layouts](register-layout.md) and [register fragments](register-fragments.md).
Each architecture fixes one register schema (a `Finmap` from typed cell names to kinds). Each
instruction has a typed id, a minimal footprint (a `RegisterLayout.Footprint` of the schema)
and a step on the storage of exactly that footprint. The step is framed into the schema by
`Footprint.frame` and into the whole architectural state by a lens. Register-only: no
memory, no instruction fetch, no decoder.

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
* x87: FCHS only (no FXCH), and no IEEE or `ProfileBridge` claim for x87 values.
* RISC-V: no memory, branches, M, F or D extensions, CSRs or traps.
* No memory operands anywhere; RIP and PC advance belong to retirement
  (`ArchFragment.X86.retire`) or `Ext.Compute.step`, outside the footprints.
