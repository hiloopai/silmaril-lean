# Wax full typing and lowering: the SIMD value lane

This is a lane of T6/T8 in [Wax full lowering](wasm/wasm-wax-full-lowering.md). It elaborates
and lowers the SIMD **value** intrinsics of [Wax](https://github.com/ocsigen/wax) `v0.3.0`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). The SIMD memory accesses
(`m.loadv128(p)`, `m.load8_lane(p, v, lane: k)`, …) belong to the memory lane; the scalar
numeric methods (`x.rotl(y)`, `x.min(y)`, `x.sqrt()`, `x.to_bits()`, …) to the numeric lane.

## Modules

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Elab.Simd.Defs` | The op table `Kind` (234 methods) and `Free` (`v128::` members), names, signatures and immediates; `elab?` | `src/lib-wasm/simd.ml` (`classify`, the naming functions, `unops`/`binops`/`ternops`, `lane_count`, `lane_scalar`, `const_*`); `typing.ml` `type_simd_vector_op_call`, `type_simd_free_intrinsic_call` |
| `Full.Compile.Lower.Simd.Defs` | `instr`, `freeInstr` and the inverse `ofInstr?`; `lower?` | `to_wasm.ml`: the `Path (v128, …)` arm, the `Simd.classify` arm of `StructGet`, `lane_imm`, `literal_string` |
| `Full.Compile.Lower.Simd.Thms` | Laws (below) | — |
| `Full.Compile.Lower.SimdTests` | Every op, constants, completeness, rejections, declining | — |

## Surface forms

| Form | Target |
| --- | --- |
| `v.<op>_<shape>(w…)`, e.g. `v.add_i32x4(w)`, `v.relaxed_madd_f32x4(b, c)` | `vecUnOp`/`vecBinOp`/`vecTernOp` |
| `v.shl_i32x4(n)`, `v.shr_s_i64x2(n)` | `vecShift` (`n : i32`) |
| `v.any_true_v128()`, `v.all_true_i8x16()`, `v.bitmask_i16x8()` | `vecTest`, `vecBitmask` (`i32`) |
| `x.splat_f32x4()` | `vecSplat` (the receiver is the lane scalar) |
| `v.extract_lane[_s\|_u]_<shape>(k)`, `v.replace_lane_<shape>(k, x)` | `vecExtract`, `vecReplace` |
| `a.shuffle_i8x16(k₀, …, k₁₅, b)` | `vecShuffle` |
| `v128::<shape>(c…)`, `v128::bitselect(a, b, c)` | `vecConst`, `vecBitselect` |

A method name is the WAT mnemonic `A.B` written `B_A`: `i32x4.add` is `add_i32x4`. Lane
immediates come first, as integer literals below the lane count (32 for `shuffle`). A
constant's lanes are numeric literals, optionally negated; an integer lane must fit its
width in the signed or unsigned range, `[-2^(b-1), 2^b - 1]`.

**Immediates in the output.** A constant keeps each lane's literal text (`inf`, `-nan`,
`nan:0x4`, `0x1p-3`, `1_0`, `255` in an `i8x16`), as upstream does. A lane index is the
literal's value. The shuffle indices are printed in decimal, as upstream prints them. The
text follows the `Target.Text` resolver contract (`TV128` for constants and shuffles).

## Interface with the dispatcher

The lane follows the lane API of `Elab.Lane`/`Lower.Lane`:

```lean
Elab.Simd.lane : ElabLane     -- name "simd": `elab? hooks.elabInstr`
Lower.Simd.lane : LowerLane   -- name "simd": `lower? typing hooks.lowerInstr`
```

No environment is needed: every `v128::` path is the lane's (an unknown member is
reported), and a method is recognised by its name. A method whose receiver elaborates
to a reference is a call through a struct field (upstream's `method_is_struct_field`).
`elab?` then restores the state and returns `none`, and the lowering declines the same
receivers (`receiver_is_value`). **Registration order:** the lane goes before the calls
lane of #7746, which takes every method call nobody else claims. Its position relative to
the memory and numeric lanes does not matter, because the names are disjoint
(`names_disjoint`).

## Laws (`Lower.Simd.Thms`)

- `Kind.ofName?_name`, `Free.ofMember?_member`: the tables read their names back, so
  the names are pairwise distinct.
- `names_disjoint`: no vector-op name is a scalar numeric method or a SIMD memory
  method, so the order of the numeric, memory and SIMD hooks does not matter.
- `ofInstr?_instr`, `freeInstr_const`: the lowering is lossless. The instruction
  determines the op and its lane index, and a constant keeps its lane text.
- `encodable`: every op that exists has an opcode in the target encoder.

The proofs are decided by the kernel (`decide +kernel`); they use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

## Evidence

`Lower.SimdTests` runs the shared dispatcher (`Elab.elabWith`/`Lower.lowerWith`) with
the lane registered before the integrator's control and calls lanes. It checks the lane
in four ways:
- **Every op.** `tests/wax-full/simd/ops.wax` is generated from the table
  (`GenOps.lean`). It has one function per op that exists, 232 in all, using the
  largest valid lane index. The test rebuilds each function from the table, then
  elaborates, lowers, resolves and encodes it, and compares the bytes with
  `wax` v0.3.0's.
- **Constants and immediates.** `extra.wax` has 17 functions:
  - constants in every shape, with lanes at both ends of their ranges, hex, `_`,
    `inf`, `-nan`, `nan:0x4`;
  - flexible literal operands settled by the op;
  - hex lane indices;
  - chains, and a constant used as a receiver.

  Further tests check the text output: lane text kept, lane values, decimal shuffle
  indices.
- **Completeness.** Every value of the target's vector-op types is enumerated,
  including those that do not exist. The ones the encoder accepts are exactly the
  table's 232.
- **Rejections and declining.**
  - 24 bad bodies are rejected. Each is in `tests/wax-full/simd/reject/`, and the
    reference compiler rejects it too.
  - A hint on a vector op is rejected.
  - A struct-field receiver, a scalar method and another namespace are declined with
    the state unchanged.

```sh
tests/wax-full/simd/check.sh path/to/wax-linux-x86_64 path/to/wasm-tools
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/simd/ops.wax
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Lower.SimdTests \
  Silmaril.Wasm.Wax.Full.Compile.Lower.Simd.Thms
```

`check.sh` runs three checks:
- both fixtures compile and validate with `wasm-tools validate --features all`
  (1.264.0);
- every rejection is rejected;
- the reference encoder still crashes on the two upstream-crash cases.

The `v0.3.0` binary has SHA-256
`b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed`, the value in the
release's `SHA256SUMS`.

## Limits

These come from upstream:
- **A deliberate difference.** Upstream registers `relaxed_laneselect` for all six
  shapes, but relaxed SIMD defines it only for the integer shapes. Upstream types
  `relaxed_laneselect_f32x4`/`_f64x2`, then fails an assertion in its encoder
  (`tests/wax-full/simd/upstream-crash/`). Here the two names are recognised, so they
  never reach another lane, but rejected when elaborated (`Kind.exists_`).
- **Kept as upstream does.** A literal receiver needs no parentheses only when it lexes
  as one token: `1.5.splat_f64x2()` parses, `1.splat_i32x4()` does not.

These are not implemented here yet:
- **Registration** in `Elab.Registry`/`Lower.Registry` belongs to the integrator. The
  tests run the shared dispatcher in the registry order of #7730 with the lane in its slot,
  and with it added last (`elabLate`).
- **Error recovery.** The first error aborts, as in the other lanes. Upstream reports
  every error, but it accepts and rejects the same bodies.
