# Architecture fragments

Single x86-64 and RV64I instructions on typed register footprints, through one generic API
over [register fragments](register-fragments.md). Each instruction has a typed id, a minimal
footprint of typed register keys and a step on the storage of exactly that footprint; the
step is framed into the whole architectural state by a `RegisterFrame`. Register-only: no
memory, no instruction fetch, no decoder.

Every module builds with `--wfail`. Nothing uses `sorry` or adds an axiom. The pinned audits
at the end of [`Examples.lean`](../../Silmaril/Machine/ArchFragment/Examples.lean) list at
most `propext`, `Classical.choice` and `Quot.sound`. Concrete runs are checked by the kernel
(`decide +kernel` or `rfl`).

## Modules

| Header | Contents |
| --- | --- |
| [`Machine/ArchFragment/Frames`](../../Silmaril/Machine/ArchFragment/Frames/Defs.lean) | `RegisterFrame.cell`, `RegisterFrame.widen` (a smaller subset of a register file inside a larger one) and its laws (`subset_comp_widen`, `widen_refl`, `widen_comp_widen`) |
| [`Machine/ArchFragment/Layout`](../../Silmaril/Machine/ArchFragment/Layout/Defs.lean) | `Layout`, `Layout.ofSchema`, `Storage`, `writeKey`; `Arch M` with `sem`, `toFrag`, `single`/`singleHom`, `familyMap`/`family`, `restrict`, `onCarrier`/`carrierHom` |
| [`Machine/ArchFragment/RiscV`](../../Silmaril/Machine/ArchFragment/RiscV/Defs.lean) | RV64I `ADD`, `ADDI`, `ADDW` |
| [`Machine/ArchFragment/X86`](../../Silmaril/Machine/ArchFragment/X86/Defs.lean) | x86-64 `ADD`, `ADDSS`, `VPXOR` (VEX.256), `VPXORD` (EVEX.512, unmasked), `FCHS` |
| [`Machine/ArchFragment/Examples`](../../Silmaril/Machine/ArchFragment/Examples.lean) | Concrete checked runs, families, common carriers, axiom pins |

Proofs longer than a few lines are in `Silmaril/Proofs/Machine/ArchFragment/`. The x86 and
RISC-V modules use only public headers of the existing models (`Silmaril.X86`,
`Silmaril.X86.Features`, `Silmaril.X86.Float`, `Silmaril.RiscV`, `Silmaril.RiscV.Ext`,
`Silmaril.Numeric.Ieee754.Std.ProfileBridge`), never their `Raw` trees.

## The generic API

A `Layout` is what an architecture needs from a register layout: the whole `State`, ordered
footprints `Fp`, typed storage `Local F` for exactly the registers of `F`, frames
`frame F : RegisterFrame State (Local F)`, and widening `widen : F ≤ G → RegisterFrame (Local G)
(Local F)` with `frame_comp_widen : (frame G).comp (widen h) = frame F`.

`Layout.ofSchema Val fields` is the one instance: a fixed backing schema, a dependent register
file `∀ k, Val k` over typed keys embedded in the state by the lens `fields`. Footprints are
`Key → Bool` with Mathlib's pointwise order and join; storage is the subtype file. Value kinds
are fixed by the schema, so footprints of different instructions agree on shared keys and their
join is again a footprint. This is a thin local adapter: a typed `RegisterLayout` (finite map
from names to kinds) should instantiate `Layout`, and nothing in the architecture modules
depends on `ofSchema` beyond the choice of instance.

Aliases are never keys. EAX is a view of the RAX key, XMMi and YMMi are views of the ZMMi key,
ST(i) is the physical slot `TOP + i` of the x87 key. Distinct keys are independent storage, so
`RegisterFrame.subset` is a genuine split of the file.

`Arch M` gives each typed instruction id a footprint and a step on the storage of that
footprint, with outcomes in `M`. Laws in `Layout/Thms.lean`:

* `untouched_sem`: a step changes nothing outside its footprint;
* `sem_eq_widen`: running an instruction on any larger footprint and framing that is the same
  step (independence of the carrier);
* `familyMap_mono`, `familyMap_compatible`, `familyMap_join`, `isLUB_familyMap`: families
  (Boolean predicates on ids) are partial maps from ids to whole-state steps, ordered by
  extension; families are always compatible and the family of `S || T` is their join;
* `carrierHom`: instructions on a common footprint that contains each of theirs, framed into
  the whole state, is an arrow of `Frag M` onto the restricted architecture.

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
| `ADDSS xmm, xmm` (legacy SSE) | `zmm d`, `zmm s`, `mxcsr` | `addss_exec`: `Features.floatExt.exec`, through `retire`; `addss_upper128`: bits 511:128 kept; `addss_value_std`: the value is `Std`'s `Isa.x86SSE` binary32 addition via `ProfileBridge.add32` (DAZ clear, FZ inactive, finite operands, in range) |
| `VPXOR ymm, ymm, ymm` (VEX.256) | three `zmm` keys | `vpxor256_exec`: `Features.Avx.exec`; `vpxor256_zmm_high`: bits 511:256 of the destination are zero |
| `VPXORD zmm, zmm, zmm` (EVEX.512, unmasked) | three `zmm` keys, no `k` key | written from the Intel SDM (Vol. 2C, PXOR); the model has no EVEX semantics to compare with. `vpxordZ_sem`, `vpxordZ_lane`, `footprint_vpxordZ_k` |
| `FCHS` | `x87` | `fchs_exec`: `Features.Fpu.exec`, never `unmodeled`; `fchsX87_regs`: only the physical slot of ST(0) under TOP can change |

The `Examples` check the overlap of views (a VEX.256 write to ZMM0 changes the XMM0 view and
zeroes bits 511:256; an SSE write keeps a marker in bits 207:200), x87 TOP-relative slots with
tags, masked and unmasked stack underflow and the pending `#MF` fault, and untouched registers,
RIP and opmasks.

## Limitations

* The layout is a local adapter (`Layout.ofSchema`); it should be instantiated by the typed
  `RegisterLayout` API once that lands, by rebasing these modules.
* x86 `ADD` covers the 64-bit register-direct form only; 32/16/8-bit views are documented as
  views of the `gpr` key, not modelled as separate steps.
* AVX-512: one unmasked EVEX.512 register form only. No EVEX decoding, no merge- or
  zero-masking, no EVEX.128/256 forms, no broadcast or memory forms, no feature or `#UD` checks.
* x87: FCHS only (no FXCH), and no IEEE or `ProfileBridge` claim for x87 values.
* RISC-V: no memory, branches, M, F or D extensions, CSRs or traps.
* No memory operands anywhere; RIP and PC advance belong to retirement (`ArchFragment.X86.retire`) or
  `Ext.Compute.step`, outside the footprints.
