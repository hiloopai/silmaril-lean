# Struct-field cast across Ail, Core and compiled C

This diagnostic runs the exact [source.c](source.c) with six initialized
values. It checks agreement for in-range inputs and records the constructed
runtime's different results for two out-of-range inputs.

```sh
tools/compiler-explorer/field-cast-runtime/check.sh
```

Use the checkout's pinned Lean/Lake and an x86-64 C compiler that accepts
`-m64`. The script also uses Bash, gzip and GNU sha256sum. `LAKE` and
`CC` can select the executables. It builds only the required Lean modules
with `--wfail`, uses temporary files, and independently diffs the two
expected output tables.

The diagnostic branch is based on main at
[`5a6e098414e494b8d6b337f32b14b3a852cc2ed3`](https://github.com/hiloopai/silmaril-lean/commit/5a6e098414e494b8d6b337f32b14b3a852cc2ed3).
The same script can use the library and capture from the [#1238 merge](https://github.com/hiloopai/silmaril-lean/commit/9726c49fe0a400f5d66a8b75440c33dcb3a40a59).

```sh
probe="$PWD/tools/compiler-explorer/field-cast-runtime/check.sh"
git worktree add --detach ../silmaril-field-cast-1238 9726c49fe0a400f5d66a8b75440c33dcb3a40a59
"$probe" ../silmaril-field-cast-1238
```

## Execution inputs and runtime identities

- **C2.** `FrontendAil` parses and types the exact bytes of `source.c` once.
  `C2.prepare` and `C2.activation` set up the typed-Ail function with a
  caller-owned `Pair` in C2's flat memory. The probe evaluates the field
  operand of the cast with `evalL` and `evalE` and the whole call with
  `callFn`. The first field holds the sentinel 91 in every run.
  [Typed-Ail entry](../../../Silmaril/Raw/Compiler/C/Sem/C2Activation.lean#L23)
- **Explorer Core.** `Project.Shapes.C.ElabAil` elaborates that very typed-Ail
  program using `TargetCoherence.linuxLP64`, an empty enum environment,
  freshness `⟨⟨[]⟩, 100, 100000⟩`, and the constructed
  `ParameterCallReturn.Example.runtime`. This runtime's `conv_int` body
  checks the destination's bounds and has an explicit zero fallback.
  [Elaborator entry](../../../Silmaril/Project/Shapes/C/Defs.lean#L173) ·
  [Constructed runtime](../../../Silmaril/Compiler/Core/ParameterCallReturn/Defs.lean#L43)
- **Captured-runtime Core.** The runner decodes the repository's existing
  `cast-narrow/core.sexp.gz`. It supplies only that document's `stdlib`
  and `impl` to `Functions.elaborate` on this diagnostic's typed Ail, with
  the same Linux LP64 configuration and freshness as the explorer and with
  empty enum and alias environments. The runtime capture is from upstream
  Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a` and declares
  `gcc_4.9.0_x86_64-apple-darwin10.8.0` as its implementation. The
  capture's original procedure and original result are independent of
  this diagnostic. [Capture procedure](../../../benchmarks/cerberus-elaboration/oracle/README.md#how-they-were-produced)
- **Both Core runs.** Start the separately elaborated `f` bodies with explicit
  initialized Core objects. Allocation 0 at 4096 stores the pointer to
  allocation 1 at 8192. The `value` load occurs at allocation 1, byte 8196,
  and yields a specified signed integer. The runner checks the shared Ail/Core
  tag identity, size 8, alignment 4, member offsets 0 and 4, the typed load, and
  the final field contents. These are bounded runs of the default schedule
  from the seeded entry, with fuel 4,000. The seeds replace ordinary program
  startup and isolate the function body.
- **Compiled C.** [reference.c](reference.c) includes the exact same
  `source.c`. The executable calls `f` on an initialized native `Pair`.
  Static assertions check x86-64 LP64, `CHAR_BIT = 8`, the signed-int range,
  and `sizeof` for `short`, `int`, `long`, pointers, and `size_t`. They
  also check the `Pair` size, alignment and offsets. The captured run used
  GCC 14.2.0 (Debian 14.2.0-19) at `-O0`.

The script verifies the first two file hashes. The other hashes identify
the constructed runtime source and dependency manifest on the two tested
commits. Both pin Lean `leanprover/lean4:nightly-2026-11-05`.

| Input | SHA-256 |
| --- | --- |
| `source.c` | `26f18e2163bb58d20af580fb059d2322345d0d355ad76a62eac9df05af6d4254` |
| `benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz` | `18880c4e09f3e81dbcd4931d0022c5fbd612e4e53bb5079d08d2321e4a9e90f4` |
| `Silmaril/Compiler/Core/ParameterCallReturn/Defs.lean` | `16a5fe65ed7b2eb7c183d06bf6971a9bfc96c4e4bfb4c2db948fb6d9ea53c779` |
| `lake-manifest.json` | `7554e4c1231c29e7a8b3d49c039b4ff8e567a27930604092c5c9876f9d4ce530` |

## Captured results

| Input | Loaded signed int | C2 | Explorer Core | Captured-runtime Core | Compiled C |
| ---: | ---: | ---: | ---: | ---: | ---: |
| -1 | -1 | 255 | 0 | 255 | 255 |
| 0 | 0 | 0 | 0 | 0 | 0 |
| 37 | 37 | 37 | 37 | 37 | 37 |
| 255 | 255 | 255 | 255 | 255 | 255 |
| 256 | 256 | 0 | 0 | 0 | 0 |
| 300 | 300 | 44 | 0 | 44 | 44 |

[expected-agreement.tsv](expected-agreement.tsv) pins the three in-range
rows. [expected-mismatch.tsv](expected-mismatch.tsv) pins the out-of-range
cases, including 256, where the zero fallback and the modulo result
coincide. C2 and both Core runs load the original signed int at offset 4
before conversion. The divergence appears after that load, when the
constructed runtime returns zero on the out-of-range conversion. Only
the Core runtime input changes between the two Core elaborations. The
rows establish concrete observations for these runs, with no general
conversion or refinement claim.
