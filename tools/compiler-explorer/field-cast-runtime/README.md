# Struct-field cast across Ail, Core and compiled C

```sh
tools/compiler-explorer/field-cast-runtime/check.sh
```

The regression uses the checkout's pinned Lean and Lake, Bash, gzip,
GNU sha256sum, and an x86-64 C compiler that accepts `-m64`. Set `LAKE` or
`CC` to select an executable. The script checks the input hashes, builds
with `--wfail`, and compares both six-row tables. The Compiler Explorer
check also runs it.

## What caused the zero

The frontend types the inner cast as signed `int` to `unsigned char` and
the outer cast as `unsigned char` to `int`. `IntegerCasts.translate`
weakly binds the translated operand, then calls `Conversion.loadedArithmetic`.
That dispatch looks up `conv_loaded_int` by name in the supplied stdlib and
passes the destination CType and loaded operand. In the historical
constructed profile, its specified branch calls `conv_int`. The latter
returns the input if `is_representable_integer` succeeds and literal zero
otherwise. The inner cast therefore returns zero for `-1`, `256` and `300`.
The enclosing cast carries forward that zero.
[Cast lowering](../../../Silmaril/Cerberus/Elaboration/IntegerCasts/Defs.lean) ·
[Runtime dispatch](../../../Silmaril/Cerberus/Elaboration/Conversion/Defs.lean) ·
[Historical runtime](../../../Silmaril/Compiler/Core/ParameterCallReturn/Defs.lean)

The production `ElabAil` used by the Explorer and `CompilesTo.Probe.docText`
now supplies `Shapes.C.Runtime.linuxLP64`. It uses the existing Core
`Ivmin`, `Ivmax` and positive-modulus `rem_f` operations. They give the same
wrapping calculation as the concrete LP64 `PEconv_int` primitive for
ordinary integer types. The primitive takes a statically embedded
`IntegerType`, while the named runtime function receives a dynamic CType.
For `unsigned char`, the bounds are 0 and 255 and
the conversion is `n mod 256`. Representable values are unchanged. The
profile implements `_Bool` via a zero comparison, preserves the exact
destination CType for unspecified loads, and selects two's-complement
wrapping for nonrepresentable signed results on this target. The standard
library symbol keys and the existing parameter-list helpers are retained.
[Production runtime](../../../Silmaril/Project/Shapes/C/Runtime/Defs.lean) ·
[Core primitives](../../../Silmaril/Raw/Cerberus/Core/Dynamics.lean) ·
[Pinned upstream std.core](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/libcore/std.core) ·
[C11 draft §6.3.1.2–3](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)

The probe compares the production and historical documents after substituting
the runtime maps. It then takes the production document and substitutes only
the historical `conv_int` binding. This single change reproduces every
historical result with the same procedure, initialized memory and load.
The direct conversion checks compare the production runtime with `PEconv_int`
for annotated integer destinations, covering unsigned 16- and 64-bit widths,
signed narrowing, in-range identity and `_Bool`. They also exercise an
unspecified operand and the concrete runner's refusal for an unmodeled
128-bit destination.

## Execution inputs and assumptions

- **C2.** `FrontendAil` parses and types the exact [source.c](source.c).
  `C2.prepare` and `C2.activation` set up the function with a caller-owned
  `Pair` in C2's flat memory. The probe checks the field operand using `evalL`
  and `evalE` and the whole call using `callFn`. Cast evaluation uses `convTo`
  on the typed mathematical value. The first field holds sentinel 91 in every
  run. [Typed-Ail entry](../../../Silmaril/Raw/Compiler/C/Sem/C2Activation.lean) ·
  [Cast evaluator](../../../Silmaril/Raw/Compiler/C/Sem/C2.lean)
- **Production and historical Core.** The same typed Ail is elaborated with
  `TargetCoherence.linuxLP64`, an empty enum environment, empty runtime aliases
  and freshness `⟨⟨[]⟩, 100, 100000⟩`. The negative regression explicitly
  supplies the known-bad `ParameterCallReturn.Example.runtime` used at the
  [handoff head](https://github.com/hiloopai/silmaril-lean/commit/742c9ac6b75de50c0752cd9c07f71bdb79ea43b5).
  The probe also checks the normal `docText` output against the production
  Ail and Core document. [Elaborator entry](../../../Silmaril/Project/Shapes/C/Defs.lean) ·
  [Explorer probe](../../../Silmaril/Project/CompilesTo/Probe/Defs.lean)
- **Captured-runtime Core.** The repository's `cast-narrow/core.sexp.gz`
  supplies only `stdlib` and `impl` to the same elaborator, with the same
  typed Ail and elaboration settings. The capture is from upstream Cerberus
  `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, implementation
  `gcc_4.9.0_x86_64-apple-darwin10.8.0`. Its original procedures and results
  are independent of this test. [Capture procedure](../../../benchmarks/cerberus-elaboration/oracle/README.md#how-they-were-produced)
- **Core execution.** Allocation 0 at 4096 stores the pointer to allocation 1
  at 8192. The procedure loads the signed `int` at address 8196 through the
  parameter slot. The probe checks the shared Ail/Core tag identity, size 8,
  alignment 4, offsets 0 and 4, the one typed signed-int load and the final
  field and sentinel contents. Each run starts at the seeded procedure body
  on the default schedule with fuel 4,000.
- **Compiled C.** [reference.c](reference.c) includes the original source and
  calls `f` on an initialized `Pair`. Its static assertions check x86-64
  LP64, `CHAR_BIT`, signed-int range, native type sizes and the `Pair` layout.
  The recorded run used GCC 14.2.0 (Debian 14.2.0-19) at `-O0`.

| Input | SHA-256 |
| --- | --- |
| `source.c` | `26f18e2163bb58d20af580fb059d2322345d0d355ad76a62eac9df05af6d4254` |
| `reference.c` | `c77bdc3e8b80fb2a7e8da3a4d1812789a0b7d40f7bd358a598182c7c7964e9cd` |
| `benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz` | `18880c4e09f3e81dbcd4931d0022c5fbd612e4e53bb5079d08d2321e4a9e90f4` |
| `Silmaril/Compiler/Core/ParameterCallReturn/Defs.lean` | `16a5fe65ed7b2eb7c183d06bf6971a9bfc96c4e4bfb4c2db948fb6d9ea53c779` |
| `lake-manifest.json` | `7554e4c1231c29e7a8b3d49c039b4ff8e567a27930604092c5c9876f9d4ce530` |

## Before and after

| Input | Loaded signed int | Historical Core | Production Core | C2 | Captured-runtime Core | Compiled C |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| -1 | -1 | 0 | 255 | 255 | 255 | 255 |
| 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 37 | 37 | 37 | 37 | 37 | 37 | 37 |
| 255 | 255 | 255 | 255 | 255 | 255 | 255 |
| 256 | 256 | 0 | 0 | 0 | 0 | 0 |
| 300 | 300 | 0 | 44 | 44 | 44 | 44 |

[expected-known-bad-runtime.tsv](expected-known-bad-runtime.tsv) pins the
historical matrix, including the coincident zero at 256.
[expected-agreement.tsv](expected-agreement.tsv) pins the corrected matrix.
The diagnostic at the handoff head reproduced the original results on main
base [5a6e098414e4](https://github.com/hiloopai/silmaril-lean/commit/5a6e098414e494b8d6b337f32b14b3a852cc2ed3)
and the [#1238 merge](https://github.com/hiloopai/silmaril-lean/commit/9726c49fe0a400f5d66a8b75440c33dcb3a40a59).

## Open proof obligations

The tables cover six prepared entries and a bounded schedule. General Ail–Core
refinement, all-schedule correctness, caller and startup behavior, and the
native ABI correspondence remain unproved here. The conversion comparison
covers ordinary integers in the concrete runner. Enums, differing target
alias layouts such as `wchar_t` and `wint_t`, wider integers, floating
conversions and full upstream runtime adequacy remain outside the evidence.
